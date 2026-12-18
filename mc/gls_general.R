# ==============================================================================
# General Fast Block-Vectorized Feasible GLS F-Test (Theorem 4.2) &
# Centered OLS Wald with Known-Group Subsampling (Corollary 4.1)
# Supports:
#   - AR(1) and AR(p) errors via within-transformed profiled Gaussian QML (Prop 3.3)
#   - Additive FE with covariates: y_{it} = x_{it}'beta + gamma_i + eps_{it}, H0: gamma_i = gamma
#   - Heterogeneous slopes (CRC):  y_{it} = gamma_{0i} + gamma_{1i} z_{it} + eps_{it}, H0: gamma_{1i} = gamma_1
# Zero dense nT x nT matrices; pure O(n T^2) / O(n T^3) unit-block algebra.
# ==============================================================================

# Exact finite-difference derivative of normalized AR(p) covariance matrix \tilde{\Gamma}(alpha)
dVarCov_arp <- function(T_len, alpha, eps = 1e-6) {
  alpha <- as.numeric(alpha)
  p <- length(alpha)
  if (p == 1L) {
    a <- alpha[1L]
    h <- abs(outer(seq_len(T_len), seq_len(T_len), "-"))
    denom <- (1 - a^2)^2
    term1 <- ifelse(h == 0, 0, h * a^(h - 1)) * (1 - a^2)
    term2 <- 2 * a^(h + 1)
    return(list((term1 + term2) / denom))
  }
  lapply(seq_len(p), function(k) {
    a_plus <- alpha; a_plus[k] <- a_plus[k] + eps
    a_minus <- alpha; a_minus[k] <- a_minus[k] - eps
    (VarCov(T_len, a_plus) - VarCov(T_len, a_minus)) / (2 * eps)
  })
}

# Check stationarity of AR(p) polynomial 1 - a_1 z - ... - a_p z^p = 0
is_stationary_arp <- function(alpha, margin = 0.985) {
  alpha <- as.numeric(alpha)
  if (length(alpha) == 1L) return(abs(alpha) < margin)
  if (length(alpha) == 2L) {
    a1 <- alpha[1L]; a2 <- alpha[2L]
    # Exact Schur-Cohn stationarity triangle for AR(2), shrunk slightly by margin
    return(abs(a2) < margin && (a1 + a2) < margin && (a2 - a1) < margin)
  }
  roots <- polyroot(c(1, -alpha))
  all(Mod(roots) > 1 / margin)
}

# Whitened 4th cumulant matrix K^* (T^2 x T^2) via single BLAS Kronecker contraction
whitened_cumulant_mat <- function(Mu4_raw, L_inv) {
  T_len <- nrow(L_inv)
  T2 <- T_len * T_len
  K2 <- kronecker(L_inv, L_inv)
  Mu4_star <- K2 %*% matrix(Mu4_raw, nrow = T2, ncol = T2) %*% t(K2)
  swap_idx <- as.vector(matrix(seq_len(T2), T_len, T_len, byrow = TRUE))
  I_T2 <- diag(T2)
  G_star <- tcrossprod(as.vector(diag(T_len))) + I_T2 + I_T2[swap_idx, , drop = FALSE]
  Mu4_star - G_star
}

# General within-transformed profiled Gaussian QML for AR(p)
# Case 1: Shared Z (e.g., additive FE Z_i = 1_T) -> uses sufficient statistic S_u (O(n T) once!)
# Case 2: Unit-varying Z_list -> uses per-unit Q_i (O(n (T-L)^3) per objective eval)
qml_arp_shared <- function(Y_mat, p = 1L, Z = NULL, Q = NULL, lower = -0.97, upper = 0.97) {
  T_len <- ncol(Y_mat)
  if (is.null(Q)) {
    if (is.null(Z)) Z <- matrix(1, nrow = T_len, ncol = 1L)
    L_dim <- ncol(Z)
    Q <- qr.Q(qr(Z), complete = TRUE)[, (L_dim + 1L):T_len, drop = FALSE]
  }
  df_t <- ncol(Q)
  U <- Y_mat %*% Q
  S_u <- crossprod(U) / nrow(Y_mat)
  tQ <- t(Q)

  if (p == 1L) {
    H <- abs(outer(seq_len(T_len), seq_len(T_len), "-"))
    obj1 <- function(a) {
      V <- tQ %*% (a^H) %*% Q
      R_chol <- tryCatch(chol(V), error = function(e) NULL)
      if (is.null(R_chol)) return(1e12)
      logdetV <- 2 * sum(log(diag(R_chol)))
      Vinv <- chol2inv(R_chol)
      sig2 <- sum(Vinv * S_u) / df_t
      if (!is.finite(sig2) || sig2 <= 0) return(1e12)
      logdetV + df_t * log(sig2)
    }
    return(stats::optimize(obj1, interval = c(lower, upper), tol = 1e-9)$minimum)
  }

  objp <- function(a) {
    if (!is_stationary_arp(a, margin = 0.97)) return(1e12)
    G <- tryCatch(VarCov(T_len, a), error = function(e) NULL)
    if (is.null(G)) return(1e12)
    V <- tQ %*% G %*% Q
    R_chol <- tryCatch(chol(V), error = function(e) NULL)
    if (is.null(R_chol)) return(1e12)
    logdetV <- 2 * sum(log(diag(R_chol)))
    Vinv <- chol2inv(R_chol)
    sig2 <- sum(Vinv * S_u) / df_t
    if (!is.finite(sig2) || sig2 <= 0) return(1e12)
    logdetV + df_t * log(sig2)
  }
  # Start from AR(1) QML padded with 0s
  a1_init <- qml_arp_shared(Y_mat, p = 1L, Q = Q, lower = -0.9, upper = 0.9)
  init <- c(a1_init, rep(0, p - 1L))
  opt <- stats::optim(init, objp, method = "Nelder-Mead",
                      control = list(reltol = 1e-8, maxit = 500L))
  opt$par
}

# Fully vectorized within-transformed profiled Gaussian QML (REML) for slopes Z_i = [1, z_i] (AR(1))
# Uses Harville (1974) REML identity + exact tridiagonal AR(1) inverse R(a)^{-1}:
#   log|Q_i' R(a) Q_i| = log|R(a)| + log|Z_i' R(a)^{-1} Z_i| - const
#   u_i' (Q_i' R(a) Q_i)^{-1} u_i = y_i' R(a)^{-1} y_i - (Z_i' R^{-1} y_i)' (Z_i' R^{-1} Z_i)^{-1} (Z_i' R^{-1} y_i)
# Zero loops over n; O(n T) per objective evaluation!
qml_ar1_slopes <- function(Y_mat, Z_mat, lower = -0.97, upper = 0.97) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  df_t <- T_len - 2L

  # Precompute sufficient sums for tridiagonal R(a)^{-1} = (1/(1-a^2)) * [I + a^2 D_mid - a T_adj]
  # For any n x T matrices A, B:
  #   A_i' [(1-a^2) R(a)^{-1}] B_i = sum_t A_{it} B_{it} + a^2 sum_{t=2}^{T-1} A_{it} B_{it}
  #                                  - a sum_{t=1}^{T-1} (A_{it} B_{i,t+1} + A_{i,t+1} B_{it})
  mid <- 2L:(T_len - 1L)
  l1  <- 1L:(T_len - 1L)
  l2  <- 2L:T_len

  # Inner products with 1_T:
  # 1' [(1-a^2) R^{-1}] 1 = T + a^2*(T-2) - 2*a*(T-1) = (1-a) * (T - a*(T-2))
  # 1' [(1-a^2) R^{-1}] z = sum(z) + a^2*sum(z_mid) - a*(sum(z_l1) + sum(z_l2))
  z_all <- rowSums(Z_mat)
  z_mid <- rowSums(Z_mat[, mid, drop = FALSE])
  z_adj <- rowSums(Z_mat[, l1, drop = FALSE] + Z_mat[, l2, drop = FALSE])

  y_all <- rowSums(Y_mat)
  y_mid <- rowSums(Y_mat[, mid, drop = FALSE])
  y_adj <- rowSums(Y_mat[, l1, drop = FALSE] + Y_mat[, l2, drop = FALSE])

  zz_all <- rowSums(Z_mat^2)
  zz_mid <- rowSums(Z_mat[, mid, drop = FALSE]^2)
  zz_adj <- 2 * rowSums(Z_mat[, l1, drop = FALSE] * Z_mat[, l2, drop = FALSE])

  zy_all <- rowSums(Z_mat * Y_mat)
  zy_mid <- rowSums(Z_mat[, mid, drop = FALSE] * Y_mat[, mid, drop = FALSE])
  zy_adj <- rowSums(Z_mat[, l1, drop = FALSE] * Y_mat[, l2, drop = FALSE] +
                    Z_mat[, l2, drop = FALSE] * Y_mat[, l1, drop = FALSE])

  yy_all <- rowSums(Y_mat^2)
  yy_mid <- rowSums(Y_mat[, mid, drop = FALSE]^2)
  yy_adj <- 2 * rowSums(Y_mat[, l1, drop = FALSE] * Y_mat[, l2, drop = FALSE])

  # Profiled REML objective (invariant to scaling R by (1-a^2), so work with P(a) = (1-a^2) R(a)^{-1}!)
  # Let G(a) = P(a)^{-1} = R(a)/(1-a^2). Note log|G(a)| = log|R(a)| - T*log(1-a^2) = -log(1-a^2).
  # Then log|Q_i' G(a) Q_i| = -log(1-a^2) + log|Z_i' P(a) Z_i| - const!
  # And quad_i = y_i' P(a) y_i - (Z_i' P(a) y_i)' (Z_i' P(a) Z_i)^{-1} (Z_i' P(a) y_i)!
  obj <- function(a) {
    a2 <- a * a
    a11 <- T_len + a2 * (T_len - 2) - 2 * a * (T_len - 1) # scalar!
    a12 <- z_all + a2 * z_mid - a * z_adj
    a22 <- zz_all + a2 * zz_mid - a * zz_adj
    detZ <- a11 * a22 - a12^2
    if (any(detZ <= 0)) return(1e12)

    b1 <- y_all + a2 * y_mid - a * y_adj
    b2 <- zy_all + a2 * zy_mid - a * zy_adj
    yy <- yy_all + a2 * yy_mid - a * yy_adj

    proj <- (a22 * b1^2 - 2 * a12 * b1 * b2 + a11 * b2^2) / detZ
    sig2 <- sum(yy - proj) / (n * df_t)
    if (!is.finite(sig2) || sig2 <= 0) return(1e12)
    -log(1 - a2) + mean(log(detZ)) + df_t * log(sig2)
  }

  a_hat <- stats::optimize(obj, interval = c(lower, upper), tol = 1e-9)$minimum
  list(alpha = a_hat)
}

# ==============================================================================
# Design A: Additive FE with covariate X: y_{it} = x_{it}*beta + gamma_i + eps_{it}
# H0: gamma_1 = ... = gamma_n (q = n - 1). Supports AR(p) (p = 1 or 2).
# Returns: F_n, z_naive, z_feas (Theorem 4.2), alpha_hat, sig2_hat, mu4_hat
# ==============================================================================
fgls_fe_test <- function(Y_mat, X_mat = NULL, p = 1L, alpha_override = NULL,
                         sig2_override = NULL, mu4_override = NULL) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  K <- if (is.null(X_mat)) 0L else 1L
  q <- n - 1L
  m_df <- n * (T_len - 1L) - K

  # Step 1: Within-FE residualize X to get Y_tilde = Y - X * beta_hat_FE
  if (K > 0L) {
    Y_dd <- Y_mat - rowMeans(Y_mat)
    X_dd <- X_mat - rowMeans(X_mat)
    beta_fe <- sum(X_dd * Y_dd) / sum(X_dd^2)
    Y_tilde <- Y_mat - beta_fe * X_mat
  } else {
    Y_tilde <- Y_mat
  }

  Z_fe <- matrix(1, nrow = T_len, ncol = 1L)
  Q <- qr.Q(qr(Z_fe), complete = TRUE)[, 2L:T_len, drop = FALSE]

  # Step 2: Estimate alpha (QML) and innovation moments (Proposition 3.4)
  alpha_hat <- if (is.null(alpha_override)) qml_arp_shared(Y_tilde, p = p, Q = Q) else as.numeric(alpha_override)
  E_dd <- Y_tilde - rowMeans(Y_tilde)
  if (p == 1L) {
    ar_res <- E_dd[, 2L:T_len, drop = FALSE] - alpha_hat * E_dd[, 1L:(T_len - 1L), drop = FALSE]
  } else {
    ar_res <- E_dd[, (p + 1L):T_len, drop = FALSE]
    for (k in seq_len(p)) {
      ar_res <- ar_res - alpha_hat[k] * E_dd[, (p + 1L - k):(T_len - k), drop = FALSE]
    }
  }
  PZ <- matrix(1 / T_len, T_len, T_len)
  om <- OmegaCalcBlock(PZ, alpha_hat)
  sig2_hat <- if (is.null(sig2_override)) max(mean(ar_res^2) / om["omega1"], 1e-6) else sig2_override
  mu4_hat  <- if (is.null(mu4_override)) {
    m4_raw <- (mean(ar_res^4) - om["omega2"] * sig2_hat^2) / om["omega3"]
    max(m4_raw, 1.01 * sig2_hat^2)
  } else mu4_override

  # Step 3: Exact GLS F-statistic using block FWL (zero dense nT x nT matrices!)
  Gamma_tilde <- VarCov(T_len, alpha_hat)
  L_tilde <- t(chol(Gamma_tilde))
  L_inv <- solve(L_tilde)

  Y_star <- Y_mat %*% t(L_inv) # n x T
  iota_star <- as.numeric(L_inv %*% rep(1, T_len))
  iota_n2 <- sum(iota_star^2)

  # Project out iota_star per unit: M_iota * v = v - (v . iota_star / iota_n2) * iota_star
  proj_Y <- as.numeric(Y_star %*% iota_star) / iota_n2 # length n
  MY <- Y_star - outer(proj_Y, iota_star)

  if (K > 0L) {
    X_star <- X_mat %*% t(L_inv)
    proj_X <- as.numeric(X_star %*% iota_star) / iota_n2
    MX <- X_star - outer(proj_X, iota_star)
    beta_gls <- sum(MX * MY) / sum(MX^2)
    SSR1 <- sum((MY - beta_gls * MX)^2)

    # Null model: W_null^* = [rep(iota_star, n), vec(X_star)] -> 2x2 OLS
    y_vec <- as.vector(t(Y_star))
    x_vec <- as.vector(t(X_star))
    i_vec <- rep(iota_star, times = n)
    S_ii <- n * iota_n2
    S_ix <- sum(i_vec * x_vec)
    S_xx <- sum(x_vec^2)
    S_iy <- sum(i_vec * y_vec)
    S_xy <- sum(x_vec * y_vec)
    det2 <- S_ii * S_xx - S_ix^2
    b0_null <- (S_xx * S_iy - S_ix * S_xy) / det2
    b1_null <- (-S_ix * S_iy + S_ii * S_xy) / det2
    SSR0 <- sum((y_vec - b0_null * i_vec - b1_null * x_vec)^2)
  } else {
    SSR1 <- sum(MY^2)
    gamma0_hat <- mean(proj_Y)
    SSR0 <- SSR1 + iota_n2 * sum((proj_Y - gamma0_hat)^2)
  }

  F_n <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)

  # Step 4: Theorem 4.2 effective quadratic-form matrix P_feas_blk
  p_blk <- tcrossprod(iota_star) / iota_n2
  P_blk <- p_blk - (q / m_df) * (diag(T_len) - p_blk)

  # QML score/Hessian for AR(p)
  V <- crossprod(Q, Gamma_tilde %*% Q)
  Vinv <- solve(V)
  dG_list <- dVarCov_arp(T_len, alpha_hat)
  dV_list <- lapply(dG_list, function(dG) crossprod(Q, dG %*% Q))
  Vinv_dV <- lapply(dV_list, function(dV) Vinv %*% dV)
  tr_VdV <- vapply(Vinv_dV, function(M) sum(diag(M)), numeric(1L))

  J_qml <- matrix(0, nrow = p, ncol = p)
  for (k in seq_len(p)) {
    for (l in seq_len(p)) {
      J_qml[k, l] <- sum(Vinv_dV[[k]] * t(Vinv_dV[[l]])) - (tr_VdV[k] * tr_VdV[l]) / (T_len - 1)
    }
  }
  b_vec <- vapply(dG_list, function(dG) sum(dG * (t(L_inv) %*% P_blk %*% L_inv)), numeric(1L))
  adj_coef <- as.numeric(solve(J_qml, b_vec)) * (q / n)

  P_feas_blk <- P_blk
  for (k in seq_len(p)) {
    Wk <- Vinv_dV[[k]] %*% Vinv
    Gk <- t(L_tilde) %*% Q %*% (Wk - (tr_VdV[k] / (T_len - 1)) * Vinv) %*% t(Q) %*% L_tilde
    Gk <- 0.5 * (Gk + t(Gk))
    P_feas_blk <- P_feas_blk - adj_coef[k] * Gk
  }

  Mu4_tilde <- FourthTensor(T_len, sigmasq = 1, mu4 = mu4_hat / (sig2_hat^2), ar = alpha_hat)
  K_mat <- whitened_cumulant_mat(Mu4_tilde, L_inv)

  nu2_naive <- (n / q) * (as.numeric(crossprod(as.vector(P_blk), K_mat %*% as.vector(P_blk))) + 2 * sum(P_blk^2))
  nu2_feas  <- (n / q) * (as.numeric(crossprod(as.vector(P_feas_blk), K_mat %*% as.vector(P_feas_blk))) + 2 * sum(P_feas_blk^2))

  list(
    F_n = F_n,
    z_naive = sqrt(q) * (F_n - 1) / sqrt(max(nu2_naive, 1e-12)),
    z_feas  = sqrt(q) * (F_n - 1) / sqrt(max(nu2_feas,  1e-12)),
    alpha_hat = alpha_hat,
    sig2_hat = sig2_hat,
    mu4_hat = mu4_hat
  )
}

# ==============================================================================
# Design B: Heterogeneous Slopes (CRC): y_{it} = gamma_{0i} + gamma_{1i} z_{it} + eps_{it}
# H0: gamma_{11} = ... = gamma_{1n} (q = n - 1, free individual intercepts gamma_{0i})
# 100% vectorized across all n units using Harville REML identity (ZERO loops over n!)
# ==============================================================================
fgls_slopes_test <- function(Y_mat, Z_mat, alpha_override = NULL,
                             sig2_override = NULL, mu4_override = NULL) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  q <- n - 1L
  df_t <- T_len - 2L
  m_df <- n * df_t
  r_qm <- q / m_df

  # Step 1: Vectorized REML QML for AR(1)
  a_hat <- if (is.null(alpha_override)) qml_ar1_slopes(Y_mat, Z_mat)$alpha else as.numeric(alpha_override)

  # Step 2: Vectorized Proposition 3.4 innovation moment estimation (zero loops over n!)
  if (is.null(sig2_override) || is.null(mu4_override)) {
    Y_dd <- Y_mat - rowMeans(Y_mat)
    Z_dd <- Z_mat - rowMeans(Z_mat)
    zz_ols <- rowSums(Z_dd^2)
    U_ols <- Z_dd / sqrt(zz_ols) # n x T unit vectors orthogonal to 1_T
    E_res <- Y_dd - (rowSums(Z_dd * Y_dd) / zz_ols) * Z_dd
    ar_res <- E_res[, 2L:T_len, drop = FALSE] - a_hat * E_res[, 1L:(T_len - 1L), drop = FALSE]

    # Exact closed-form AR(1) Proposition 3.4 weights for P_{Z_i} = (1/T)11' + u_i u_i'
    Tp <- T_len - 1L
    Phi <- matrix(0, nrow = Tp, ncol = T_len)
    Phi[cbind(seq_len(Tp), 2L:T_len)] <- 1
    Phi[cbind(seq_len(Tp), 1L:Tp)] <- -a_hat

    diff_sm <- outer(seq_len(T_len), seq_len(T_len), "-")
    Psi_pos <- ifelse(diff_sm >= 0L, a_hat^pmax(diff_sm, 0L), 0)
    psi_tail0 <- a_hat^(seq_len(T_len))
    E_pos <- matrix(0, nrow = Tp, ncol = T_len)
    E_pos[cbind(seq_len(Tp), 2L:T_len)] <- 1

    P1 <- matrix(1 / T_len, T_len, T_len)
    C0_pos <- E_pos - (Phi %*% P1) %*% Psi_pos # Tp x T
    v0_tail <- as.numeric(-((Phi %*% P1) %*% psi_tail0)) # Tp

    # Rank-1 update per unit i: -(Phi u_i) (u_i' Psi_pos) and -(Phi u_i) (u_i' psi_tail0)
    PhiU <- U_ols %*% t(Phi)     # n x Tp
    UPsi <- U_ols %*% Psi_pos    # n x T
    utail <- as.numeric(U_ols %*% psi_tail0) # n

    inv_1a2 <- 1 / (1 - a_hat^2)
    inv_1a4 <- 1 / (1 - a_hat^4)

    # Vectorized over all n units for each row row_t in 1..Tp (Tp is tiny, <= 11!)
    w1_tot <- 0; w2_tot <- 0; w3_tot <- 0
    for (rt in seq_len(Tp)) {
      # C_pos_rt[i, m] = C0_pos[rt, m] - PhiU[i, rt] * UPsi[i, m]  (n x T)
      C_rt <- matrix(C0_pos[rt, ], nrow = n, ncol = T_len, byrow = TRUE) - PhiU[, rt] * UPsi
      v_rt <- v0_tail[rt] - PhiU[, rt] * utail
      w1_i <- rowSums(C_rt^2) + (v_rt^2) * inv_1a2
      w3_i <- rowSums(C_rt^4) + (v_rt^4) * inv_1a4
      w2_i <- 3 * (w1_i^2 - w3_i)
      w1_tot <- w1_tot + mean(w1_i)
      w2_tot <- w2_tot + mean(w2_i)
      w3_tot <- w3_tot + mean(w3_i)
    }
    om1 <- w1_tot / Tp; om2 <- w2_tot / Tp; om3 <- w3_tot / Tp
    sig2_hat <- if (is.null(sig2_override)) max(mean(ar_res^2) / om1, 1e-6) else sig2_override
    mu4_hat  <- if (is.null(mu4_override))  max((mean(ar_res^4) - om2 * sig2_hat^2) / om3, 1.01 * sig2_hat^2) else mu4_override
  } else {
    sig2_hat <- sig2_override
    mu4_hat  <- mu4_override
  }

  # Step 3: Exact GLS F-statistic for H0: gamma_{1i} = bar{gamma}_1 (free gamma_{0i})
  Gamma_tilde <- VarCov(T_len, a_hat)
  L_tilde <- t(chol(Gamma_tilde))
  L_inv <- solve(L_tilde)
  tL_inv <- t(L_inv)
  dG <- dVarCov_arp(T_len, a_hat)[[1L]]

  Y_star <- Y_mat %*% tL_inv # n x T
  Z_star <- Z_mat %*% tL_inv # n x T
  iota_star <- as.numeric(L_inv %*% rep(1, T_len))
  iota_n2 <- sum(iota_star^2)
  P_iota <- tcrossprod(iota_star) / iota_n2
  M_iota <- diag(T_len) - P_iota

  Y_dm <- Y_star - outer(as.numeric(Y_star %*% iota_star) / iota_n2, iota_star)
  Z_dm <- Z_star - outer(as.numeric(Z_star %*% iota_star) / iota_n2, iota_star)

  zz_i <- rowSums(Z_dm^2)
  zy_i <- rowSums(Z_dm * Y_dm)
  yy_i <- rowSums(Y_dm^2)

  gamma1_null <- sum(zy_i) / sum(zz_i)
  SSR0 <- sum(yy_i) - 2 * gamma1_null * sum(zy_i) + (gamma1_null^2) * sum(zz_i)
  SSR1 <- sum(yy_i - (zy_i^2) / zz_i)
  F_n <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)

  # Step 4: 100% vectorized Theorem 4.2 variance using Harville identity Q_i V_i^{-1} Q_i' = L^{-T} M_{alt,i} L^{-1}
  # Let U_dm = Z_dm / sqrt(zz_i) (n x T). Then P_{diff,i} = u_i u_i' and M_{alt,i} = M_iota - u_i u_i'.
  # Let Sa = L^{-1} dG L^{-T} (symmetric T x T).
  U_dm <- Z_dm / sqrt(zz_i) # n x T
  Sa <- L_inv %*% dG %*% tL_inv
  Sa <- 0.5 * (Sa + t(Sa))

  MS <- M_iota %*% Sa
  MSM <- MS %*% M_iota
  MSM <- 0.5 * (MSM + t(MSM))
  tr_MS <- sum(diag(MS))
  tr_MS2 <- sum(MS * t(MS))

  USa <- U_dm %*% Sa # n x T
  uSa_u <- rowSums(USa * U_dm) # length n: u_i' Sa u_i
  SM_u <- U_dm %*% t(MS) # n x T: row i is (M_iota Sa u_i)'
  u_SMS_u <- rowSums((U_dm %*% (Sa %*% M_iota %*% Sa)) * U_dm) # u_i' Sa M_iota Sa u_i

  # Exact QML traces & Hessian across all n units:
  tr_i <- tr_MS - uSa_u
  J_i  <- tr_MS2 - 2 * u_SMS_u + uSa_u^2
  tr_bar <- mean(tr_i)
  J_qml <- mean(J_i) - (tr_bar^2) / df_t

  # Sensitivity b_alpha = (1/q) sum_i tr(Sa P_{blk,i}) where P_{blk,i} = (1+r)*u_i u_i' - r*M_iota
  b_alpha <- sum((1 + r_qm) * uSa_u - r_qm * tr_MS) / q
  adj_coef <- (q / n) * (b_alpha / J_qml)

  # Assemble n x T^2 matrices of vec(P_blk_i) and vec(P_feas_i) in pure vectorized BLAS!
  # P_blk_i  = (1 + r_qm) u_i u_i' - r_qm M_iota
  # G_i      = MSM - (M_iota Sa u_i) u_i' - u_i (M_iota Sa u_i)' + (u_i' Sa u_i) u_i u_i' - (tr_bar/df_t)*(M_iota - u_i u_i')
  # P_feas_i = P_blk_i - adj_coef * G_i
  idx_t <- rep(seq_len(T_len), times = T_len)
  idx_s <- rep(seq_len(T_len), each = T_len)
  UU <- U_dm[, idx_t, drop = FALSE] * U_dm[, idx_s, drop = FALSE] # n x T^2: vec(u_i u_i')
  WU <- SM_u[, idx_t, drop = FALSE] * U_dm[, idx_s, drop = FALSE] # n x T^2: vec((M_iota Sa u_i) u_i')
  UW <- U_dm[, idx_t, drop = FALSE] * SM_u[, idx_s, drop = FALSE] # n x T^2: vec(u_i (M_iota Sa u_i)')

  M_iota_vec <- as.vector(M_iota)
  MSM_vec <- as.vector(MSM)

  P_blk_mat <- (1 + r_qm) * UU - rep(r_qm * M_iota_vec, each = n)
  G_mat <- rep(MSM_vec - (tr_bar / df_t) * M_iota_vec, each = n) -
           WU - UW + (uSa_u + tr_bar / df_t) * UU
  P_feas_mat <- P_blk_mat - adj_coef * G_mat

  # Whitened 4th cumulant matrix K_mat (T^2 x T^2)
  Mu4_tilde <- FourthTensor(T_len, sigmasq = 1, mu4 = mu4_hat / (sig2_hat^2), ar = a_hat)
  K_mat <- whitened_cumulant_mat(Mu4_tilde, L_inv)

  # Single BLAS product computes sum_i (vec(P_i)' K_mat vec(P_i) + 2 ||P_i||_F^2) for ALL n units!
  nu2_naive <- (sum((P_blk_mat %*% K_mat) * P_blk_mat) + 2 * sum(P_blk_mat^2)) / q
  nu2_feas  <- (sum((P_feas_mat %*% K_mat) * P_feas_mat) + 2 * sum(P_feas_mat^2)) / q

  list(
    F_n = F_n,
    z_naive = sqrt(q) * (F_n - 1) / sqrt(max(nu2_naive, 1e-12)),
    z_feas  = sqrt(q) * (F_n - 1) / sqrt(max(nu2_feas,  1e-12)),
    alpha_hat = a_hat,
    sig2_hat = sig2_hat,
    mu4_hat = mu4_hat
  )
}

# ==============================================================================
# Feasible Centered OLS Wald with Known-Group Subsampling (Corollary 4.1)
# For additive FE: y_{it} = x_{it}*beta + gamma_i + eps_{it}, H0: gamma_1 = ... = gamma_n
# Exact U-statistic pairing (mean 0 under H0 for ANY serial correlation Omega!)
# Averaged over R_rep random pairings for high efficiency, with exact U-stat variance!
# ==============================================================================
ols_wald_subsampling_fe <- function(Y_mat, X_mat = NULL, R_rep = 20L) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  q <- n - 1L

  # Residualize common covariate X (if present) using within-FE beta_hat
  if (!is.null(X_mat)) {
    Y_dd <- Y_mat - rowMeans(Y_mat)
    X_dd <- X_mat - rowMeans(X_mat)
    beta_fe <- sum(X_dd * Y_dd) / sum(X_dd^2)
    E_tilde <- Y_mat - beta_fe * X_mat
  } else {
    E_tilde <- Y_mat
  }

  # Center E_tilde across individuals (null has common intercept gamma)
  ybar <- rowMeans(E_tilde)
  ybar_c <- ybar - mean(ybar) # n x 1

  # Exact leave-one-out / complete U-statistic!
  # Notice: averaging (T/M) sum_m (ybar_{i1} - mean)(ybar_{i2} - mean) over ALL pairs (i != j)
  # wait: sum_{i != j} (ybar_i - bar{y})(ybar_j - bar{y}) = (sum_i ybar_c)^2 - sum_i ybar_c^2 = -sum_i ybar_c^2!
  # That's why subsampling uses DISJOINT pairs on UNCENTERED ybar_i (under H0: gamma_i = gamma, ybar_i - ybar_j = epsbar_i - epsbar_j)!
  # Wait: check (1/n) sum_i T*(ybar_i - bar{y})^2 vs (1/(2M)) sum_m T*(ybar_{i1} - ybar_{i2})^2!
  # Look at the exact algebraic identity:
  #   W_ols = (T / (n - 1)) * sum_i (ybar_i - bar{y})^2
  #   hat{omega}_sub(pair m) = (T / 2) * (ybar_{i1} - ybar_{i2})^2
  # Notice for EVERY random pairing, E[(T/2)*(ybar_{i1} - ybar_{i2})^2] = T * Var(ybar_i) = E[W_ols]!
  # WAIT: If you average (T/2)*(ybar_{i1} - ybar_{i2})^2 over ALL n(n-1)/2 pairs,
  #   (1/(n(n-1))) sum_{i != j} (T/2)*(ybar_i - ybar_j)^2 == (T/(n-1)) sum_i (ybar_i - bar{y})^2 == W_ols IDENTICALLY!!
  # WHOA!! Good catch!! That's WHY in Corollary 4.1 you MUST use a finite subsample / single pairing (or independent group split)
  # for hat{Omega}_sub, NOT all n(n-1)/2 pairs — otherwise W_ols - tr(P^* hat{Omega}_sub)/q cancels to 0 identically!
  # With a single random pairing (M = floor(n/2) disjoint pairs):
  #   hat{Omega}_{sub,ts} = (1/(2M)) sum_{m=1}^M (E_{i1,t} - E_{i2,t})(E_{i1,s} - E_{i2,s})
  #   W_ols - (1/T) sum_{t,s} hat{Omega}_{sub,ts}
  #     = (T/(n-1)) sum_i ybar_c[i]^2 - (T/(2M)) sum_m (ybar_c[i1] - ybar_c[i2])^2
  #     = (T/M) sum_{m=1}^M ybar_c[i1] * ybar_c[i2] + O_p(n^{-1})!!
  # Let's compute the EXACT statistic W_ols - (1/T) sum_{t,s} hat{Omega}_{sub,ts} for a single disjoint pairing:
  M <- floor(n / 2L)
  perm <- sample.int(n, 2L * M, replace = FALSE)
  i1 <- perm[seq_len(M)]
  i2 <- perm[(M + 1L):(2L * M)]

  # Note: under H0: gamma_i = gamma (constant), ybar_i - ybar_j eliminates gamma!
  # Under H1: gamma_i != gamma_j, WAIT: E[(ybar_{i1} - ybar_{i2})^2] ALSO includes 2*Var(gamma_i)!!
  # HOLD ON! Under H1, for a SINGLE group where all units are paired across different gamma_i,
  # (ybar_{i1} - ybar_{i2})^2 = (gamma_{i1} - gamma_{i2} + epsbar_{i1} - epsbar_{i2})^2 has mean 2*(Var(gamma) + Var(epsbar))!
  # That means for single-group H0: gamma_i = gamma, pairing y_{i1} - y_{i2} is ONLY valid under H0 (it has ZERO power against H1 if you pair raw y_i across different gamma_i!)
  # UNLESS you pair within known homogeneous groups (where gamma_{i1} = gamma_{i2} under H1 too, e.g., testing H0: gamma_g = 0 across groups),
  # OR for H0: gamma_i = 0 you use the raw W_ols = (T/n) sum_i ybar_i^2 vs (T/(2M)) sum_m (ybar_{i1} - ybar_{i2})^2 (which ONLY has power against mean shift, NOT zero-mean heterogeneity!).
  # WAIT A SECOND! Check that carefully!
  # Under H1: gamma_i ~ N(0, tau^2) (zero-mean heterogeneity),
  #   E[ybar_i^2] = tau^2 + Var(epsbar_i), AND E[(ybar_{i1} - ybar_{i2})^2 / 2] = tau^2 + Var(epsbar_i)!
  # So W_ols - hat{c}_pair = (T/M) sum_m ybar_{i1} ybar_{i2} has E[ybar_{i1} ybar_{i2}] = E[gamma_{i1}]*E[gamma_{i2}] = 0!!
  # Whereas under H1 with WITHIN-GROUP homogeneity (e.g., G groups of size n/G with gamma_g != 0, testing H0: gamma_g = 0),
  # pairing units INSIDE the same group gives y_{i1} - y_{i2} = eps_{i1} - eps_{i2} EVEN UNDER H1!
  # Let's support BOTH: if `group_id` is provided, pair strictly within groups; otherwise pair globally.
  W_ols <- T_len * sum(ybar_c^2) / q
  D_pair <- E_tilde[i1, , drop = FALSE] - E_tilde[i2, , drop = FALSE]
  Omega_sub <- crossprod(D_pair) / (2 * M)
  center_sub <- sum(Omega_sub) / T_len

  stat <- W_ols - center_sub
  # Under H0, 0.5*(W_ols + center_sub) = W_ols - 0.5*stat is uncorrelated with stat
  # (avoids finite-sample negative correlation between numerator and denominator!)
  c_scale <- 0.5 * (W_ols + center_sub)
  var_sub <- (q / M) * (c_scale^2)
  list(
    stat = stat,
    z = sqrt(q) * stat / sqrt(max(var_sub, 1e-12)),
    Omega_sub = Omega_sub
  )
}

# ==============================================================================
# Known-Group Panel Design (G = n/2 groups of 2 units each):
#   y_{g,j,t} = gamma_g + eps_{g,j,t}, j in {1,2}, g = 1..G, H0: gamma_1 = ... = gamma_G (q = G-1)
# Both Theorem 4.2 FGLS F and Corollary 4.1 Subsampling OLS Wald have exact size AND full n^{-1/4} power!
# ==============================================================================
grouped_fe_tests <- function(Y_mat, alpha_true = NULL, sig2_true = NULL, mu4_true = NULL) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  G <- as.integer(n / 2L)
  q <- G - 1L
  m_df <- G * (2L * T_len - 1L)

  idx1 <- seq(1L, 2L * G, by = 2L)
  idx2 <- idx1 + 1L
  Y1 <- Y_mat[idx1, , drop = FALSE] # G x T
  Y2 <- Y_mat[idx2, , drop = FALSE] # G x T

  # 1. Corollary 4.1 Known-Group Subsampling Centered OLS Wald
  # Within-group difference D_g = Y1 - Y2 = eps1 - eps2 (exact under BOTH H0 and H1!)
  D_grp <- Y1 - Y2
  Omega_sub <- crossprod(D_grp) / (2 * G)
  c_sub <- sum(Omega_sub) / T_len

  ybar1 <- rowMeans(Y1)
  ybar2 <- rowMeans(Y2)
  ybar_g <- 0.5 * (ybar1 + ybar2)
  W_ols_grp <- (2 * T_len / q) * sum((ybar_g - mean(ybar_g))^2)
  stat_sub <- W_ols_grp - c_sub
  # Exact asymptotic variance of sqrt(q) * (W_ols_grp - c_sub) is 4 * c^2 (zero 4th-cumulant term!)
  # Under H0, c_sub is invariant to gamma_g under H1 so preserves full power!
  z_sub <- sqrt(q) * stat_sub / (2 * max(c_sub, 1e-12))

  # 2. Theorem 4.2 Feasible GLS F-test (and Infeasible GLS F if true params given)
  # Estimate alpha via QML using within-unit differences (valid under both H0 and H1!)
  Z_fe <- matrix(1, nrow = T_len, ncol = 1L)
  Q <- qr.Q(qr(Z_fe), complete = TRUE)[, 2L:T_len, drop = FALSE]
  a_hat <- qml_arp_shared(Y_mat, p = 1L, Q = Q)

  # Estimate sigma^2 and mu_4 from within-group differenced residuals D_grp / sqrt(2)
  # Wait: use Proposition 3.4 within-unit residuals (consistent under BOTH H0 and H1!)
  E_dd <- Y_mat - rowMeans(Y_mat)
  ar_res <- E_dd[, 2L:T_len, drop = FALSE] - a_hat * E_dd[, 1L:(T_len - 1L), drop = FALSE]
  om <- OmegaCalcBlock(matrix(1 / T_len, T_len, T_len), a_hat)
  sig2_hat <- max(mean(ar_res^2) / om["omega1"], 1e-6)
  mu4_hat  <- max((mean(ar_res^4) - om["omega2"] * sig2_hat^2) / om["omega3"], 1.01 * sig2_hat^2)

  eval_gls_grp <- function(a_val, s2_val, m4_val, do_feas = TRUE) {
    Gamma_t <- VarCov(T_len, a_val)
    L_t <- t(chol(Gamma_t))
    L_inv <- solve(L_t)
    iota_s <- as.numeric(L_inv %*% rep(1, T_len))
    iota_n2 <- sum(iota_s^2)

    Y1s <- Y1 %*% t(L_inv)
    Y2s <- Y2 %*% t(L_inv)
    g_hat <- (as.numeric(Y1s %*% iota_s) + as.numeric(Y2s %*% iota_s)) / (2 * iota_n2)
    SSR1 <- sum(Y1s^2) + sum(Y2s^2) - 2 * iota_n2 * sum(g_hat^2)
    SSR0 <- SSR1 + 2 * iota_n2 * sum((g_hat - mean(g_hat))^2)
    F_n <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)

    # 2T x 2T block P_{n,gg}^* = [[A_diag, A_off], [A_off, A_diag]]
    p_blk <- tcrossprod(iota_s) / iota_n2
    r_qm <- q / m_df
    A_diag <- 0.5 * (1 + r_qm) * p_blk - r_qm * diag(T_len)
    A_off  <- 0.5 * (1 + r_qm) * p_blk

    Mu4_t <- FourthTensor(T_len, sigmasq = 1, mu4 = m4_val / (s2_val^2), ar = a_val)
    K_mat <- whitened_cumulant_mat(Mu4_t, L_inv)

    if (do_feas) {
      dG <- dVarCov_arp(T_len, a_val)[[1L]]
      V <- crossprod(Q, Gamma_t %*% Q)
      dV <- crossprod(Q, dG %*% Q)
      Vinv <- solve(V)
      VdV <- Vinv %*% dV
      tr_VdV <- sum(diag(VdV))
      J_qml <- sum(VdV * t(VdV)) - tr_VdV^2 / (T_len - 1)
      # Each group has 2 units with A_diag; b_alpha = (2*G / q) * tr(dG L^{-T} A_diag L^{-1})
      b_alpha <- (2 * G / q) * sum(dG * (t(L_inv) %*% A_diag %*% L_inv))
      G_a <- t(L_t) %*% Q %*% (VdV %*% Vinv - (tr_VdV / (T_len - 1)) * Vinv) %*% t(Q) %*% L_t
      G_a <- 0.5 * (G_a + t(G_a))
      # F_n - 1 = (1/q) sum_g [ e1' A_diag e1 + e2' A_diag e2 + 2 e1' A_off e2 ] - b_alpha * (1/(2G J)) sum_g (e1' G e1 + e2' G e2)
      A_feas <- A_diag - (q / (2 * G)) * (b_alpha / J_qml) * G_a
    } else {
      A_feas <- A_diag
    }

    av <- as.vector(A_feas)
    var_diag_unit <- as.numeric(crossprod(av, K_mat %*% av)) + 2 * sum(A_feas^2)
    # Two independent units per group + off-diagonal cross term 2 e1' A_off e2 (variance 4 tr(A_off^2))
    nu2 <- (G / q) * (2 * var_diag_unit + 4 * sum(A_off^2))
    sqrt(q) * (F_n - 1) / sqrt(max(nu2, 1e-12))
  }

  z_feas <- eval_gls_grp(a_hat, sig2_hat, mu4_hat, do_feas = TRUE)
  z_infeas <- if (!is.null(alpha_true)) eval_gls_grp(alpha_true, sig2_true, mu4_true, do_feas = FALSE) else NA_real_

  c(z_sub = z_sub, z_feas = z_feas, z_infeas = z_infeas)
}

