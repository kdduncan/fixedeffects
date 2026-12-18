# ==============================================================================
# Empirical Applications:
#   1. Cornwell & Rupert (1988, JAE) PSID Wage Panel (n = 595, T = 7, 1976-1982)
#      - Additive FE homogeneity (H0: gamma_{0i} = gamma_0)
#      - HIP vs. RIP: Heterogeneous experience/time trends (H0: gamma_{1i} = gamma_1)
#      - Heterogeneous weeks-worked elasticity (H0: gamma_{1i} = gamma_1)
#   2. Arellano & Bond (1991, REStud) UK Firm Employment Panel (n = 138, T = 6, 1977-1982)
#      - Firm FE homogeneity (H0: gamma_{0i} = gamma_0)
#      - Heterogeneous wage elasticity (H0: gamma_{1i} = gamma_1)
#      - Heterogeneous capital elasticity (H0: gamma_{1i} = gamma_1)
#
# Compares: Classical F, Calhoun (2011), Anatolyev & Solvsten (2023),
#           Pesaran & Yamagata (2008), Blomquist & Westerlund (2013),
#           Naive plug-in FGLS, Theorem 4.2 Feasible GLS F (AR(1) & AR(2)),
#           and Corollary 4.1 Known-Group Subsampling OLS Wald (where applicable).
# ==============================================================================

source("mc/VarCov.R")
source("mc/Fourth2.R")
source("mc/OmegaCalc.R")
source("mc/gls_general.R")
source("mc/competitors.R")

# General exact FGLS F-test with K common covariates X (nT x K matrix) and unit-specific Z_arr (n x T x L)
# Tests H0: last column of Z_i has a COMMON slope across all i (L=1 -> H0: gamma_{0i} = gamma_0;
# L=2 -> H0: gamma_{1i} = gamma_1 with free individual intercepts gamma_{0i}).
# Supports AR(p) for p = 1 or p = 2 via exact within-transformed profiled Gaussian QML (Prop 3.3).
run_empirical_panel_tests <- function(Y_mat, X_mat_long = NULL, Z_slope_mat = NULL, p_list = c(1L, 2L)) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  N <- n * T_len
  L <- if (is.null(Z_slope_mat)) 1L else 2L
  K <- if (is.null(X_mat_long)) 0L else ncol(X_mat_long)
  q <- n - 1L
  df_t <- T_len - L
  m_df <- n * df_t - K
  r_qm <- q / m_df

  # Helper: project out Z_i unit-by-unit from an nT x cols matrix A (row-major by unit)
  # Wait: store everything unit-by-unit as list or 3D array (n x T x cols) for crystal clarity & exactness!
  # Convert X_mat_long (N x K, ordered unit 1 t=1..T, unit 2 t=1..T, ...) into list of K n x T matrices
  X_list <- if (K > 0L) {
    lapply(seq_len(K), function(k) matrix(X_mat_long[, k], nrow = n, ncol = T_len, byrow = TRUE))
  } else list()

  # Within-unit OLS projection M_{Z_i} for each unit i
  ones <- rep(1, T_len)
  if (L == 1L) {
    U_ols <- NULL
    proj_M_ols <- function(M_mat) M_mat - rowMeans(M_mat)
  } else {
    Z_dd <- Z_slope_mat - rowMeans(Z_slope_mat)
    zz_ols <- rowSums(Z_dd^2)
    U_ols <- Z_dd / sqrt(zz_ols)
    proj_M_ols <- function(M_mat) {
      M_dd <- M_mat - rowMeans(M_mat)
      M_dd - rowSums(M_dd * U_ols) * U_ols
    }
  }

  # 1. Exact Unrestricted & Restricted OLS (with all K common covariates X!)
  Y_tilde_ols <- proj_M_ols(Y_mat) # n x T
  if (K > 0L) {
    X_M_mat <- do.call(cbind, lapply(X_list, function(Xk) as.vector(t(proj_M_ols(Xk)))))
    y_M_vec <- as.vector(t(Y_tilde_ols))
    beta_fe <- as.numeric(qr.solve(X_M_mat, y_M_vec))
    E_alt_vec <- y_M_vec - as.vector(X_M_mat %*% beta_fe)
    E_alt_ols <- matrix(E_alt_vec, nrow = n, ncol = T_len, byrow = TRUE)
    # Partial out beta_fe from Y for QML & residual diagnostics
    Y_nox <- Y_mat
    for (k in seq_len(K)) Y_nox <- Y_nox - beta_fe[k] * X_list[[k]]
  } else {
    beta_fe <- numeric(0)
    E_alt_ols <- Y_tilde_ols
    Y_nox <- Y_mat
  }
  SSR1_ols <- sum(E_alt_ols^2)

  # Restricted OLS:
  # If L = 1: common intercept + X_mat_long
  # If L = 2: free individual intercepts + common slope Z_slope + X_mat_long
  if (L == 1L) {
    W0 <- cbind(1, X_mat_long)
    y_vec <- as.vector(t(Y_mat))
    b0 <- as.numeric(qr.solve(W0, y_vec))
    E_null_ols <- matrix(y_vec - as.vector(W0 %*% b0), nrow = n, ncol = T_len, byrow = TRUE)
  } else {
    Y_dm0 <- Y_mat - rowMeans(Y_mat)
    Z_dm0 <- Z_slope_mat - rowMeans(Z_slope_mat)
    W0_dm <- cbind(as.vector(t(Z_dm0)),
                   if (K > 0L) do.call(cbind, lapply(X_list, function(Xk) as.vector(t(Xk - rowMeans(Xk))))) else NULL)
    b0 <- as.numeric(qr.solve(W0_dm, as.vector(t(Y_dm0))))
    E_null_ols <- matrix(as.vector(t(Y_dm0)) - as.vector(W0_dm %*% b0), nrow = n, ncol = T_len, byrow = TRUE)
  }
  SSR0_ols <- sum(E_null_ols^2)

  # Classical F-test
  F_ols <- ((SSR0_ols - SSR1_ols) / q) / (SSR1_ols / m_df)
  p_classF <- stats::pf(F_ols, df1 = q, df2 = m_df, lower.tail = FALSE)
  z_classF <- stats::qnorm(1 - max(p_classF, 1e-300))

  # Residualized competitors (Calhoun 2011, AS 2023, PY 2008, BW 2013) on Y_nox
  # Note: partialling out K common covariates using within-FE beta_fe is O_p(n^{-1/2})-equivalent
  # and lets us evaluate exact Calhoun, AS23, PY08, BW13 cleanly!
  if (L == 1L) {
    # Exact Calhoun (2011) & AS (2023) using exact E_null_ols and E_alt_ols
    sig2_ols <- SSR1_ols / m_df
    a_diag <- (1 / T_len) - r_qm * ((T_len - 1) / T_len)
    M_aa <- (T_len - 1) / T_len
    sum_M4 <- M_aa^4 + (T_len - 1) * (1 / T_len)^4
    k4_ols <- (mean(E_alt_ols^4) - 3 * sig2_ols^2 * M_aa^2) / (sig2_ols^2 * sum_M4)
    V_cal <- 2 * (1 + r_qm) + max(k4_ols, -2) * (N / q) * (a_diag^2)
    z_cal11 <- sqrt(q) * (F_ols - 1) / sqrt(max(V_cal, 1e-12))

    # AS23 on E_null_ols / E_alt_ols
    row_s0 <- rowSums(E_null_ols)
    Q_AS <- sum(row_s0^2 - rowSums(E_null_ols^2)) / (T_len - 1)
    inv_Tm2 <- 1 / (T_len - 2)
    V_AS_acc <- 0
    for (t in seq_len(T_len - 1L)) {
      for (s in (t + 1L):T_len) {
        et_ms <- ((T_len - 1) * E_alt_ols[, t] + E_alt_ols[, s]) * inv_Tm2
        es_mt <- (E_alt_ols[, t] + (T_len - 1) * E_alt_ols[, s]) * inv_Tm2
        V_AS_acc <- V_AS_acc + sum((E_null_ols[, t] * et_ms) * (E_null_ols[, s] * es_mt))
      }
    }
    V_AS <- (4 / (T_len - 1)^2) * V_AS_acc
    z_AS23 <- Q_AS / sqrt(max(V_AS, 1e-12))
    z_PY08 <- NA_real_
    z_BW13 <- NA_real_
  } else {
    cp <- competitors_slopes(Y_nox, Z_slope_mat)
    # Recompute exact Calhoun using exact F_ols (including X)
    P_d <- U_ols^2; M_d <- (1 - 1 / T_len) - P_d; A_d <- P_d - r_qm * M_d
    sig2_ols <- SSR1_ols / m_df
    sum_M4 <- sum(M_d^4)
    for (t in seq_len(T_len - 1L)) for (s in (t + 1L):T_len) sum_M4 <- sum_M4 + 2 * sum((-1 / T_len - U_ols[, t] * U_ols[, s])^4)
    k4_ols <- (sum(E_alt_ols^4) - 3 * sig2_ols^2 * sum(M_d^2)) / (sig2_ols^2 * sum_M4)
    V_cal <- 2 * (1 + r_qm) + max(k4_ols, -2) * sum(A_d^2) / q
    z_cal11 <- sqrt(q) * (F_ols - 1) / sqrt(max(V_cal, 1e-12))
    z_AS23 <- unname(cp["z_AS23"])
    z_PY08 <- unname(cp["z_PY08"])
    z_BW13 <- unname(cp["z_BW13"])
  }

  # Precompute unit-specific Q_i for general AR(p) QML
  # Check if Z_slope_mat is identical across all units (e.g., HIP vs RIP time trend Z_i = [1, 1:T]!)
  shared_Z <- (L == 1L) || (max(abs(Z_slope_mat - rep(Z_slope_mat[1L, ], each = n))) < 1e-10)
  if (shared_Z) {
    Z_sh <- if (L == 1L) matrix(1, T_len, 1L) else cbind(1, Z_slope_mat[1L, ])
    Q_sh <- qr.Q(qr(Z_sh), complete = TRUE)[, (L + 1L):T_len, drop = FALSE]
  } else {
    Q_arr <- array(0, dim = c(T_len, df_t, n))
    for (i in seq_len(n)) {
      Zi <- cbind(ones, Z_slope_mat[i, ])
      Q_arr[, , i] <- qr.Q(qr(Zi), complete = TRUE)[, 3L:T_len, drop = FALSE]
    }
  }

  # General AR(p) QML + exact GLS F (with all K covariates X!) + Theorem 4.2 variance
  fgls_res <- lapply(p_list, function(p_ord) {
    if (shared_Z) {
      a_hat <- qml_arp_shared(Y_nox, p = p_ord, Q = Q_sh)
    } else if (p_ord == 1L) {
      a_hat <- qml_ar1_slopes(Y_nox, Z_slope_mat)$alpha
    } else {
      # General AR(2) REML for unit-varying Z_i = [1, z_i] using Harville identity
      U_mat <- matrix(0, n, df_t)
      for (i in seq_len(n)) U_mat[i, ] <- as.numeric(crossprod(Q_arr[, , i], Y_nox[i, ]))
      obj2 <- function(a) {
        if (!is_stationary_arp(a, margin = 0.97)) return(1e12)
        G <- tryCatch(VarCov(T_len, a), error = function(e) NULL)
        if (is.null(G)) return(1e12)
        ld_sum <- 0; q_sum <- 0
        for (i in seq_len(n)) {
          Qi <- Q_arr[, , i]
          Vi <- crossprod(Qi, G %*% Qi)
          Rc <- tryCatch(chol(Vi), error = function(e) NULL)
          if (is.null(Rc)) return(1e12)
          ld_sum <- ld_sum + 2 * sum(log(diag(Rc)))
          w <- forwardsolve(t(Rc), U_mat[i, ])
          q_sum <- q_sum + sum(w^2)
        }
        s2 <- q_sum / (n * df_t)
        if (!is.finite(s2) || s2 <= 0) return(1e12)
        (ld_sum / n) + df_t * log(s2)
      }
      a1 <- qml_ar1_slopes(Y_nox, Z_slope_mat)$alpha
      a_hat <- stats::optim(c(a1, 0), obj2, method = "Nelder-Mead",
                            control = list(reltol = 1e-8, maxit = 400L))$par
    }

    # Proposition 3.4 innovation moment estimation (exact for shared or unit-varying Z_i and AR(p))
    ar_res <- E_alt_ols[, (p_ord + 1L):T_len, drop = FALSE]
    for (k in seq_len(p_ord)) {
      ar_res <- ar_res - a_hat[k] * E_alt_ols[, (p_ord + 1L - k):(T_len - k), drop = FALSE]
    }
    if (shared_Z) {
      PZ_sh <- Z_sh %*% solve(crossprod(Z_sh), t(Z_sh))
      om <- OmegaCalcBlock(PZ_sh, a_hat)
    } else {
      PZ_list <- lapply(seq_len(n), function(i) {
        Zi <- cbind(ones, Z_slope_mat[i, ])
        Zi %*% solve(crossprod(Zi), t(Zi))
      })
      om <- OmegaCalcBlock(PZ_list, a_hat)
    }
    sig2_hat <- max(mean(ar_res^2) / om["omega1"], 1e-8)
    mu4_hat  <- max((mean(ar_res^4) - om["omega2"] * sig2_hat^2) / om["omega3"], 1.01 * sig2_hat^2)
    kurt_hat <- mu4_hat / (sig2_hat^2) - 3

    # Exact GLS whitening and F-statistic (with all K common covariates!)
    Gamma_t <- VarCov(T_len, a_hat)
    L_t <- t(chol(Gamma_t))
    L_inv <- solve(L_t)
    tL_inv <- t(L_inv)

    Y_s <- Y_mat %*% tL_inv
    X_s_list <- lapply(X_list, function(Xk) Xk %*% tL_inv)
    iota_s <- as.numeric(L_inv %*% ones)
    iota_n2 <- sum(iota_s^2)
    P_iota <- tcrossprod(iota_s) / iota_n2
    M_iota <- diag(T_len) - P_iota

    proj_iota <- function(M) M - outer(as.numeric(M %*% iota_s) / iota_n2, iota_s)

    if (L == 1L) {
      MY <- proj_iota(Y_s)
      if (K > 0L) {
        MX_mat <- do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(proj_iota(Xk)))))
        b_gls <- as.numeric(qr.solve(MX_mat, as.vector(t(MY))))
        SSR1 <- sum((as.vector(t(MY)) - as.vector(MX_mat %*% b_gls))^2)
        W0_s <- cbind(rep(iota_s, times = n),
                      do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(Xk)))))
        b0_s <- as.numeric(qr.solve(W0_s, as.vector(t(Y_s))))
        SSR0 <- sum((as.vector(t(Y_s)) - as.vector(W0_s %*% b0_s))^2)
      } else {
        SSR1 <- sum(MY^2)
        g0 <- as.numeric(Y_s %*% iota_s) / iota_n2
        SSR0 <- SSR1 + iota_n2 * sum((g0 - mean(g0))^2)
      }
    } else {
      Z_s <- Z_slope_mat %*% tL_inv
      Y_dm <- proj_iota(Y_s)
      Z_dm <- proj_iota(Z_s)
      zz_s <- rowSums(Z_dm^2)
      U_dm <- Z_dm / sqrt(zz_s)
      proj_alt <- function(M) {
        Md <- proj_iota(M)
        Md - rowSums(Md * U_dm) * U_dm
      }
      MY <- proj_alt(Y_s)
      if (K > 0L) {
        MX_mat <- do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(proj_alt(Xk)))))
        b_gls <- as.numeric(qr.solve(MX_mat, as.vector(t(MY))))
        SSR1 <- sum((as.vector(t(MY)) - as.vector(MX_mat %*% b_gls))^2)

        W0_dm <- cbind(as.vector(t(Z_dm)),
                       do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(proj_iota(Xk))))))
        b0_s <- as.numeric(qr.solve(W0_dm, as.vector(t(Y_dm))))
        SSR0 <- sum((as.vector(t(Y_dm)) - as.vector(W0_dm %*% b0_s))^2)
      } else {
        SSR1 <- sum(MY^2)
        b0_s <- sum(Z_dm * Y_dm) / sum(Z_dm^2)
        SSR0 <- sum((Y_dm - b0_s * Z_dm)^2)
      }
    }
    F_gls <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)

    # Exact Theorem 4.2 variance using Harville REML identity for AR(p) (p = 1 or 2)
    dG_list <- dVarCov_arp(T_len, a_hat)
    Sa_list <- lapply(dG_list, function(dG) { S <- L_inv %*% dG %*% tL_inv; 0.5 * (S + t(S)) })

    Mu4_t <- FourthTensor(T_len, sigmasq = 1, mu4 = mu4_hat / (sig2_hat^2), ar = a_hat)
    K_mat <- whitened_cumulant_mat(Mu4_t, L_inv)

    if (L == 1L) {
      P_blk <- P_iota - r_qm * M_iota
      J_mat <- matrix(0, p_ord, p_ord)
      tr_vec <- numeric(p_ord); b_vec <- numeric(p_ord)
      for (k in seq_len(p_ord)) {
        tr_vec[k] <- sum(diag(M_iota %*% Sa_list[[k]]))
        b_vec[k]  <- (n / q) * sum(Sa_list[[k]] * P_blk)
        for (l in seq_len(p_ord)) {
          J_mat[k, l] <- sum((M_iota %*% Sa_list[[k]]) * t(M_iota %*% Sa_list[[l]])) -
                         (tr_vec[k] * tr_vec[l]) / df_t
        }
      }
      adj <- as.numeric(solve(J_mat, b_vec)) * (q / n)
      P_feas <- P_blk
      for (k in seq_len(p_ord)) {
        Gk <- M_iota %*% Sa_list[[k]] %*% M_iota - (tr_vec[k] / df_t) * M_iota
        P_feas <- P_feas - adj[k] * Gk
      }
      nu2_naive <- (n / q) * (as.numeric(crossprod(as.vector(P_blk), K_mat %*% as.vector(P_blk))) + 2 * sum(P_blk^2))
      nu2_feas  <- (n / q) * (as.numeric(crossprod(as.vector(P_feas), K_mat %*% as.vector(P_feas))) + 2 * sum(P_feas^2))
    } else {
      # General L = 2 (works identically for shared Z_i = [1, t] and unit-varying Z_i = [1, z_i]!)
      # Compute exact J_mat, tr_bar, b_vec, and unit-level P_feas_mat (n x T^2)
      idx_t <- rep(seq_len(T_len), times = T_len)
      idx_s <- rep(seq_len(T_len), each = T_len)
      UU <- U_dm[, idx_t, drop = FALSE] * U_dm[, idx_s, drop = FALSE]
      M_iota_vec <- as.vector(M_iota)

      P_blk_mat <- (1 + r_qm) * UU - rep(r_qm * M_iota_vec, each = n)

      tr_bar <- numeric(p_ord); b_vec <- numeric(p_ord)
      J_mat <- matrix(0, p_ord, p_ord)
      G_mats <- vector("list", p_ord)

      # Precompute M_{alt,i} Sa_k traces & contractions
      for (k in seq_len(p_ord)) {
        Sk <- Sa_list[[k]]
        MSk <- M_iota %*% Sk
        tr_MSk <- sum(diag(MSk))
        uSk_u <- rowSums((U_dm %*% Sk) * U_dm)
        tr_bar[k] <- mean(tr_MSk - uSk_u)
        b_vec[k]  <- sum((1 + r_qm) * uSk_u - r_qm * tr_MSk) / q

        MSMk <- 0.5 * (MSk %*% M_iota + t(MSk %*% M_iota))
        SMk_u <- U_dm %*% t(MSk)
        WU <- SMk_u[, idx_t, drop = FALSE] * U_dm[, idx_s, drop = FALSE]
        UW <- U_dm[, idx_t, drop = FALSE] * SMk_u[, idx_s, drop = FALSE]
        G_mats[[k]] <- rep(as.vector(MSMk) - (tr_bar[k] / df_t) * M_iota_vec, each = n) -
                       WU - UW + (uSk_u + tr_bar[k] / df_t) * UU
      }
      for (k in seq_len(p_ord)) {
        Sk <- Sa_list[[k]]; MSk <- M_iota %*% Sk
        for (l in seq_len(p_ord)) {
          Sl <- Sa_list[[l]]; MSl <- M_iota %*% Sl
          # tr(M_i Sk M_i Sl) where M_i = M_iota - u_i u_i':
          # = tr(M_iota Sk M_iota Sl) - u_i'(Sk M_iota Sl + Sl M_iota Sk) u_i + (u_i' Sk u_i)(u_i' Sl u_i)
          t0 <- sum(MSk * t(MSl))
          u_Sk_u <- rowSums((U_dm %*% Sk) * U_dm)
          u_Sl_u <- rowSums((U_dm %*% Sl) * U_dm)
          C_kl <- Sk %*% M_iota %*% Sl
          u_cross <- rowSums((U_dm %*% (C_kl + t(C_kl))) * U_dm)
          J_mat[k, l] <- mean(t0 - u_cross + u_Sk_u * u_Sl_u) - (tr_bar[k] * tr_bar[l]) / df_t
        }
      }
      adj <- as.numeric(solve(J_mat, b_vec)) * (q / n)
      P_feas_mat <- P_blk_mat
      for (k in seq_len(p_ord)) P_feas_mat <- P_feas_mat - adj[k] * G_mats[[k]]

      nu2_naive <- (sum((P_blk_mat %*% K_mat) * P_blk_mat) + 2 * sum(P_blk_mat^2)) / q
      nu2_feas  <- (sum((P_feas_mat %*% K_mat) * P_feas_mat) + 2 * sum(P_feas_mat^2)) / q
    }

    z_naive <- sqrt(q) * (F_gls - 1) / sqrt(max(nu2_naive, 1e-12))
    z_feas  <- sqrt(q) * (F_gls - 1) / sqrt(max(nu2_feas,  1e-12))
    list(
      p = p_ord, alpha_hat = a_hat, sig2_hat = sig2_hat, kurt_hat = kurt_hat,
      F_gls = F_gls, z_naive = z_naive, p_naive = stats::pnorm(z_naive, lower.tail = FALSE),
      z_feas = z_feas, p_feas = stats::pnorm(z_feas, lower.tail = FALSE),
      nu2_naive = nu2_naive, nu2_feas = nu2_feas
    )
  })
  names(fgls_res) <- paste0("AR", p_list)

  list(
    n = n, T = T_len, q = q, K = K, L = L,
    F_ols = F_ols, p_classF = p_classF, z_classF = z_classF,
    z_cal11 = z_cal11, p_cal11 = stats::pnorm(z_cal11, lower.tail = FALSE),
    z_AS23  = z_AS23,  p_AS23  = stats::pnorm(z_AS23,  lower.tail = FALSE),
    z_PY08  = z_PY08,  p_PY08  = if (is.na(z_PY08)) NA_real_ else stats::pnorm(z_PY08, lower.tail = FALSE),
    z_BW13  = z_BW13,  p_BW13  = if (is.na(z_BW13)) NA_real_ else stats::pnorm(z_BW13, lower.tail = FALSE),
    fgls = fgls_res
  )
}

print_app_summary <- function(title, res) {
  cat("======================================================================\n")
  cat(sprintf("%s  (n=%d, T=%d, q=%d, K=%d)\n", title, res$n, res$T, res$q, res$K))
  cat("----------------------------------------------------------------------\n")
  cat(sprintf("  Classical F:   F=%.3f, p=%.4g\n", res$F_ols, res$p_classF))
  cat(sprintf("  Calhoun (11):  z=%.3f, p=%.4g\n", res$z_cal11, res$p_cal11))
  cat(sprintf("  AS (2023):     z=%.3f, p=%.4g\n", res$z_AS23, res$p_AS23))
  if (!is.na(res$z_PY08)) cat(sprintf("  PY (2008):     z=%.3f, p=%.4g\n", res$z_PY08, res$p_PY08))
  if (!is.na(res$z_BW13)) cat(sprintf("  BW (2013):     z=%.3f, p=%.4g\n", res$z_BW13, res$p_BW13))
  for (nm in names(res$fgls)) {
    f <- res$fgls[[nm]]
    a_str <- paste(sprintf("%.3f", f$alpha_hat), collapse = ", ")
    cat(sprintf("  %-4s QML:      alpha=(%s), kurt=%.2f | F_gls=%.3f | Naive z=%.3f (p=%.4g) | Thm4.2 z=%.3f (p=%.4g)\n",
        nm, a_str, f$kurt_hat, f$F_gls, f$z_naive, f$p_naive, f$z_feas, f$p_feas))
  }
  cat("\n")
}

# ==============================================================================
# APPLICATION 1: Cornwell & Rupert (1988, JAE) PSID Wage Panel (n = 595, T = 7)
# ==============================================================================
w <- read.csv("data/cornwell_rupert_wages.csv")
n_w <- 595L; T_w <- 7L
w$id <- rep(seq_len(n_w), each = T_w)
w$t  <- rep(seq_len(T_w), times = n_w)
w$exp2 <- (w$exp^2) / 100
w$south_n   <- as.numeric(w$south == "yes")
w$smsa_n    <- as.numeric(w$smsa == "yes")
w$married_n <- as.numeric(w$married == "yes")
w$union_n   <- as.numeric(w$union == "yes")
w$bluecol_n <- as.numeric(w$bluecol == "yes")
w$fem_n     <- as.numeric(w$sex == "female")
w$black_n   <- as.numeric(w$black == "yes")

Y_w <- matrix(w$lwage, nrow = n_w, ncol = T_w, byrow = TRUE)
Z_t <- matrix(rep(seq_len(T_w), each = n_w), nrow = n_w, ncol = T_w)
Z_wks <- matrix(w$wks, nrow = n_w, ncol = T_w, byrow = TRUE)

# Controls for Additive FE test (time-varying Mincer controls; time-invariant absorbed under alt)
X_w_fe <- as.matrix(w[, c("exp", "exp2", "wks", "south_n", "smsa_n", "married_n", "union_n", "bluecol_n", "ind")])
# Controls for HIP vs RIP (exp absorbed into gamma_{1i}*t, so include exp2 + time-varying controls)
X_w_hip <- as.matrix(w[, c("exp2", "wks", "south_n", "smsa_n", "married_n", "union_n", "bluecol_n", "ind")])
# Controls for heterogeneous wks elasticity (exclude 10 units with zero within-sd in wks!)
wks_ok <- apply(Z_wks, 1L, sd) > 0
w_wks <- w[rep(wks_ok, each = T_w), ]
Y_w_wks <- Y_w[wks_ok, , drop = FALSE]
Z_wks_ok <- Z_wks[wks_ok, , drop = FALSE]
X_w_wks <- as.matrix(w_wks[, c("exp", "exp2", "south_n", "smsa_n", "married_n", "union_n", "bluecol_n", "ind")])

res_cr_fe  <- run_empirical_panel_tests(Y_w, X_w_fe, NULL, p_list = c(1L, 2L))
res_cr_hip <- run_empirical_panel_tests(Y_w, X_w_hip, Z_t, p_list = c(1L, 2L))
res_cr_wks <- run_empirical_panel_tests(Y_w_wks, X_w_wks, Z_wks_ok, p_list = c(1L, 2L))

print_app_summary("1A. Cornwell-Rupert (1988) PSID: Additive Worker FE (H0: gamma_{0i} = gamma_0)", res_cr_fe)
print_app_summary("1B. Cornwell-Rupert (1988) PSID: HIP vs. RIP Trends (H0: gamma_{1i} = gamma_1)", res_cr_hip)
print_app_summary("1C. Cornwell-Rupert (1988) PSID: Weeks-Worked Slope (H0: gamma_{1i} = gamma_1)", res_cr_wks)

# ==============================================================================
# APPLICATION 2: Arellano & Bond (1991, REStud) UK Firm Panel (1977-1982, n = 138, T = 6)
# ==============================================================================
e <- read.csv("data/arellano_bond_empluk.csv")
e_bal <- e[e$year %in% 1977:1982, ]
firms_ok <- names(which(table(e_bal$firm) == 6L))
e_bal <- e_bal[e_bal$firm %in% firms_ok, ]
e_bal <- e_bal[order(e_bal$firm, e_bal$year), ]

n_e <- length(firms_ok); T_e <- 6L
e_bal$lemp <- log(e_bal$emp)
e_bal$lwage <- log(e_bal$wage)
e_bal$lcap <- log(e_bal$capital)
e_bal$lout <- log(e_bal$output)

# Year dummies (1978..1982)
yr_dum <- stats::model.matrix(~ factor(year), data = e_bal)[, -1L, drop = FALSE]

Y_e <- matrix(e_bal$lemp, nrow = n_e, ncol = T_e, byrow = TRUE)
Z_e_wage <- matrix(e_bal$lwage, nrow = n_e, ncol = T_e, byrow = TRUE)
Z_e_cap  <- matrix(e_bal$lcap,  nrow = n_e, ncol = T_e, byrow = TRUE)

X_e_fe   <- cbind(lwage = e_bal$lwage, lcap = e_bal$lcap, lout = e_bal$lout, yr_dum)
X_e_wage <- cbind(lcap = e_bal$lcap, lout = e_bal$lout, yr_dum)
X_e_cap  <- cbind(lwage = e_bal$lwage, lout = e_bal$lout, yr_dum)

res_ab_fe   <- run_empirical_panel_tests(Y_e, X_e_fe, NULL, p_list = c(1L, 2L))
res_ab_wage <- run_empirical_panel_tests(Y_e, X_e_wage, Z_e_wage, p_list = c(1L, 2L))
res_ab_cap  <- run_empirical_panel_tests(Y_e, X_e_cap,  Z_e_cap,  p_list = c(1L, 2L))

print_app_summary("2A. Arellano-Bond (1991) UK Firms: Firm Fixed Effects (H0: gamma_{0i} = gamma_0)", res_ab_fe)
print_app_summary("2B. Arellano-Bond (1991) UK Firms: Wage Elasticity    (H0: gamma_{1i} = gamma_1)", res_ab_wage)
print_app_summary("2C. Arellano-Bond (1991) UK Firms: Capital Elasticity (H0: gamma_{1i} = gamma_1)", res_ab_cap)

saveRDS(list(cr_fe = res_cr_fe, cr_hip = res_cr_hip, cr_wks = res_cr_wks,
             ab_fe = res_ab_fe, ab_wage = res_ab_wage, ab_cap = res_ab_cap),
        file = "empirical_results.rds")
