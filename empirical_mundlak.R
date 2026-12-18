# ==============================================================================
# Mundlak / Correlated Random Effects (CRE) & Two-Way Mundlak (TWM) Tests
#
# 1. Cornwell & Rupert (1988, JAE) PSID (n = 595, T = 7):
#    - M1A: Mundlak intercept sufficiency (H0: gamma_{0i} = M_i' pi)
#    - M1B: Mundlak HIP trend sufficiency (H0: gamma_{1i} = M_i' pi)
#    - M1C: Mundlak weeks-worked CRC sufficiency (H0: gamma_{1i} = M_i' pi)
# 2. Arellano & Bond (1991, REStud) UK Firms (n = 138, T = 6):
#    - M2A: Mundlak firm FE sufficiency (H0: gamma_{0i} = M_i' pi)
#    - M2B: Mundlak wage-elasticity CRC sufficiency (H0: gamma_{1i} = M_i' pi)
#    - M2C: Mundlak capital-elasticity CRC sufficiency (H0: gamma_{1i} = M_i' pi)
# 3. Callaway & Sant'Anna (2021) / Wooldridge (2021) Staggered DiD `mpdta` (n = 500, T = 5):
#    - M3A: Wooldridge Two-Way Mundlak county FE sufficiency
#           (H0: gamma_{0i} = gamma_{g(i)} + pi * lpop_i)
#    - M3B: Within-cohort parallel-trends heterogeneity test
#           (H0: gamma_{1i} = gamma_{1,g(i)} + pi_1 * lpop_i)
# ==============================================================================

source("mc/VarCov.R")
source("mc/Fourth2.R")
source("mc/OmegaCalc.R")
source("mc/gls_general.R")
source("mc/competitors.R")

# Exact QR-based OLS residual & rank helper (handles collinearity automatically!)
qr_ols_ssr <- function(W, y) {
  qrW <- qr(W)
  rk <- qrW$rank
  if (rk == 0L) return(list(ssr = sum(y^2), resid = y, rank = 0L))
  W_full <- W[, qrW$pivot[seq_len(rk)], drop = FALSE]
  b <- qr.coef(qr(W_full), y)
  res <- y - as.vector(W_full %*% b)
  list(ssr = sum(res^2), resid = res, rank = rk, coef = b)
}

# General Mundlak CRE / CRC / TWM hypothesis test engine
# Y_mat:       n x T outcome matrix
# X_mat_long:  nT x K common controls (row-major by unit i=1..n, t=1..T)
# M_unit:      n x r_M matrix of unit-level Mundlak predictors (incl. intercept column 1!)
# Z_slope_mat: NULL for L=1 (intercept test H0: gamma_{0i} = M_i' pi),
#              or n x T matrix for L=2 (slope test H0: gamma_{1i} = M_i' pi, free gamma_{0i})
run_mundlak_test <- function(Y_mat, X_mat_long, M_unit, Z_slope_mat = NULL, p_list = c(1L, 2L)) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  N <- n * T_len
  L <- if (is.null(Z_slope_mat)) 1L else 2L
  K_raw <- if (is.null(X_mat_long)) 0L else ncol(X_mat_long)
  r_M <- ncol(M_unit)
  df_t <- T_len - L
  ones <- rep(1, T_len)

  X_list <- if (K_raw > 0L) {
    lapply(seq_len(K_raw), function(k) matrix(X_mat_long[, k], nrow = n, ncol = T_len, byrow = TRUE))
  } else list()

  # Unit-level OLS projection M_{Z_i}
  if (L == 1L) {
    U_ols <- NULL
    proj_M_ols <- function(Mat) Mat - rowMeans(Mat)
  } else {
    Z_dd <- Z_slope_mat - rowMeans(Z_slope_mat)
    zz_ols <- rowSums(Z_dd^2)
    U_ols <- Z_dd / sqrt(zz_ols)
    proj_M_ols <- function(Mat) {
      Mdd <- Mat - rowMeans(Mat)
      Mdd - rowSums(Mdd * U_ols) * U_ols
    }
  }

  # 1. Unrestricted OLS (within-unit projection + common X)
  Y_M <- proj_M_ols(Y_mat)
  if (K_raw > 0L) {
    X_M <- do.call(cbind, lapply(X_list, function(Xk) as.vector(t(proj_M_ols(Xk)))))
    fit1 <- qr_ols_ssr(X_M, as.vector(t(Y_M)))
    K_eff <- fit1$rank
    E_alt_ols <- matrix(fit1$resid, nrow = n, ncol = T_len, byrow = TRUE)
    # Partial out X from Y using unrestricted FE beta
    qrX <- qr(X_M)
    piv_X <- qrX$pivot[seq_len(K_eff)]
    Y_nox <- Y_mat
    for (j in seq_len(K_eff)) Y_nox <- Y_nox - fit1$coef[j] * X_list[[piv_X[j]]]
  } else {
    K_eff <- 0L
    fit1 <- list(ssr = sum(Y_M^2), rank = 0L)
    E_alt_ols <- Y_M
    Y_nox <- Y_mat
  }
  SSR1_ols <- fit1$ssr
  m_df <- n * df_t - K_eff

  # 2. Restricted OLS (Mundlak null model!)
  # L = 1: W0 = [M_long, X_long]  (where M_long repeats M_unit[i,] for t=1..T)
  # L = 2: free gamma_{0i}, W0_dm = [M_long * z_dm, X_dm]
  M_long <- M_unit[rep(seq_len(n), each = T_len), , drop = FALSE]
  if (L == 1L) {
    W0_ols <- cbind(M_long, X_mat_long)
    fit0 <- qr_ols_ssr(W0_ols, as.vector(t(Y_mat)))
    E_null_ols <- matrix(fit0$resid, nrow = n, ncol = T_len, byrow = TRUE)
    q <- (n + K_eff) - fit0$rank
  } else {
    Z_dm0 <- Z_slope_mat - rowMeans(Z_slope_mat)
    z_dm0_vec <- as.vector(t(Z_dm0))
    MZ_dm0 <- M_long * z_dm0_vec # N x r_M Mundlak slope interactions!
    X_dm0 <- if (K_raw > 0L) do.call(cbind, lapply(X_list, function(Xk) as.vector(t(Xk - rowMeans(Xk))))) else NULL
    W0_ols <- cbind(MZ_dm0, X_dm0)
    fit0 <- qr_ols_ssr(W0_ols, as.vector(t(Y_mat - rowMeans(Y_mat))))
    E_null_ols <- matrix(fit0$resid, nrow = n, ncol = T_len, byrow = TRUE)
    q <- (n + K_eff) - fit0$rank
  }
  SSR0_ols <- fit0$ssr
  r_qm <- q / m_df

  # Classical F & Calhoun (2011)
  F_ols <- ((SSR0_ols - SSR1_ols) / q) / (SSR1_ols / m_df)
  p_classF <- stats::pf(F_ols, df1 = q, df2 = m_df, lower.tail = FALSE)
  sig2_ols <- SSR1_ols / m_df
  if (L == 1L) {
    a_diag <- (1 / T_len) - r_qm * ((T_len - 1) / T_len)
    M_aa <- (T_len - 1) / T_len
    sum_M4 <- M_aa^4 + (T_len - 1) * (1 / T_len)^4
    k4_ols <- (mean(E_alt_ols^4) - 3 * sig2_ols^2 * M_aa^2) / (sig2_ols^2 * sum_M4)
    V_cal <- 2 * (1 + r_qm) + max(k4_ols, -2) * (N / q) * (a_diag^2)
  } else {
    P_d <- U_ols^2; M_d <- (1 - 1 / T_len) - P_d; A_d <- P_d - r_qm * M_d
    sum_M4 <- sum(M_d^4)
    for (t in seq_len(T_len - 1L)) for (s in (t + 1L):T_len) sum_M4 <- sum_M4 + 2 * sum((-1 / T_len - U_ols[, t] * U_ols[, s])^4)
    k4_ols <- (sum(E_alt_ols^4) - 3 * sig2_ols^2 * sum(M_d^2)) / (sig2_ols^2 * sum_M4)
    V_cal <- 2 * (1 + r_qm) + max(k4_ols, -2) * sum(A_d^2) / q
  }
  z_cal11 <- sqrt(q) * (F_ols - 1) / sqrt(max(V_cal, 1e-12))

  # QML setup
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

  # Fit AR(p) QML + Exact GLS F (with full Mundlak null!) + Theorem 4.2 variance
  fgls_res <- lapply(p_list, function(p_ord) {
    if (shared_Z) {
      a_hat <- qml_arp_shared(Y_nox, p = p_ord, Q = Q_sh)
    } else if (p_ord == 1L) {
      a_hat <- qml_ar1_slopes(Y_nox, Z_slope_mat)$alpha
    } else {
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

    # Proposition 3.4 innovation moments
    ar_res <- E_alt_ols[, (p_ord + 1L):T_len, drop = FALSE]
    for (k in seq_len(p_ord)) ar_res <- ar_res - a_hat[k] * E_alt_ols[, (p_ord + 1L - k):(T_len - k), drop = FALSE]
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

    # Exact GLS whitening and F-statistic (with Mundlak null!)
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
      if (K_raw > 0L) {
        MX <- do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(proj_iota(Xk)))))
        SSR1 <- qr_ols_ssr(MX, as.vector(t(MY)))$ssr
      } else {
        SSR1 <- sum(MY^2)
      }
      # Whitened Mundlak null: M_unit[i,] * iota_s[t] + X_s
      iota_long <- rep(iota_s, times = n)
      W0_s <- cbind(M_long * iota_long,
                    if (K_raw > 0L) do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(Xk)))) else NULL)
      SSR0 <- qr_ols_ssr(W0_s, as.vector(t(Y_s)))$ssr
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
      if (K_raw > 0L) {
        MX <- do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(proj_alt(Xk)))))
        SSR1 <- qr_ols_ssr(MX, as.vector(t(MY)))$ssr
      } else {
        SSR1 <- sum(MY^2)
      }
      # Whitened Mundlak CRC null: free gamma_{0i}, M_unit[i,] * Z_dm[i,t] + proj_iota(X_s)
      MZ_dm <- M_long * as.vector(t(Z_dm))
      W0_s <- cbind(MZ_dm,
                    if (K_raw > 0L) do.call(cbind, lapply(X_s_list, function(Xk) as.vector(t(proj_iota(Xk))))) else NULL)
      SSR0 <- qr_ols_ssr(W0_s, as.vector(t(Y_dm)))$ssr
    }
    F_gls <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)

    # Exact Theorem 4.2 variance using Harville REML identity
    dG_list <- dVarCov_arp(T_len, a_hat)
    Sa_list <- lapply(dG_list, function(dG) { S <- L_inv %*% dG %*% tL_inv; 0.5 * (S + t(S)) })
    Mu4_t <- FourthTensor(T_len, sigmasq = 1, mu4 = mu4_hat / (sig2_hat^2), ar = a_hat)
    K_mat <- whitened_cumulant_mat(Mu4_t, L_inv)

    if (L == 1L) {
      P_blk <- P_iota - r_qm * M_iota
      J_mat <- matrix(0, p_ord, p_ord); tr_vec <- numeric(p_ord); b_vec <- numeric(p_ord)
      for (k in seq_len(p_ord)) {
        tr_vec[k] <- sum(diag(M_iota %*% Sa_list[[k]]))
        b_vec[k]  <- (n / q) * sum(Sa_list[[k]] * P_blk)
        for (l in seq_len(p_ord)) {
          J_mat[k, l] <- sum((M_iota %*% Sa_list[[k]]) * t(M_iota %*% Sa_list[[l]])) - (tr_vec[k] * tr_vec[l]) / df_t
        }
      }
      adj <- as.numeric(solve(J_mat, b_vec)) * (q / n)
      P_feas <- P_blk
      for (k in seq_len(p_ord)) P_feas <- P_feas - adj[k] * (M_iota %*% Sa_list[[k]] %*% M_iota - (tr_vec[k] / df_t) * M_iota)
      nu2_naive <- (n / q) * (as.numeric(crossprod(as.vector(P_blk), K_mat %*% as.vector(P_blk))) + 2 * sum(P_blk^2))
      nu2_feas  <- (n / q) * (as.numeric(crossprod(as.vector(P_feas), K_mat %*% as.vector(P_feas))) + 2 * sum(P_feas^2))
    } else {
      idx_t <- rep(seq_len(T_len), times = T_len); idx_s <- rep(seq_len(T_len), each = T_len)
      UU <- U_dm[, idx_t, drop = FALSE] * U_dm[, idx_s, drop = FALSE]
      M_iota_vec <- as.vector(M_iota)
      P_blk_mat <- (1 + r_qm) * UU - rep(r_qm * M_iota_vec, each = n)

      tr_bar <- numeric(p_ord); b_vec <- numeric(p_ord)
      J_mat <- matrix(0, p_ord, p_ord); G_mats <- vector("list", p_ord)
      for (k in seq_len(p_ord)) {
        Sk <- Sa_list[[k]]; MSk <- M_iota %*% Sk
        tr_MSk <- sum(diag(MSk)); uSk_u <- rowSums((U_dm %*% Sk) * U_dm)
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
          t0 <- sum(MSk * t(MSl))
          u_Sk_u <- rowSums((U_dm %*% Sk) * U_dm); u_Sl_u <- rowSums((U_dm %*% Sl) * U_dm)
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
    list(p = p_ord, alpha_hat = a_hat, kurt_hat = kurt_hat, F_gls = F_gls,
         z_naive = z_naive, p_naive = stats::pnorm(z_naive, lower.tail = FALSE),
         z_feas  = z_feas,  p_feas  = stats::pnorm(z_feas,  lower.tail = FALSE))
  })
  names(fgls_res) <- paste0("AR", p_list)

  list(n = n, T = T_len, q = q, K_eff = K_eff, r_M = r_M,
       F_ols = F_ols, p_classF = p_classF, z_cal11 = z_cal11,
       p_cal11 = stats::pnorm(z_cal11, lower.tail = FALSE), fgls = fgls_res)
}

print_m <- function(label, res) {
  cat(sprintf("%-56s (n=%d, T=%d, q=%d)\n", label, res$n, res$T, res$q))
  cat(sprintf("  Class F=%.3f (p=%.3g) | Calhoun z=%.2f (p=%.3g)\n",
      res$F_ols, res$p_classF, res$z_cal11, res$p_cal11))
  for (nm in names(res$fgls)) {
    f <- res$fgls[[nm]]
    astr <- paste(sprintf("%.3f", f$alpha_hat), collapse = ", ")
    cat(sprintf("  %-4s a=(%s) k4=%.1f | F_gls=%.3f | Naive z=%.2f | Thm4.2 z=%.2f (p=%.4g)\n",
        nm, astr, f$kurt_hat, f$F_gls, f$z_naive, f$z_feas, f$p_feas))
  }
  cat("\n")
}

# ==============================================================================
# 1. Cornwell & Rupert (1988) PSID: Mundlak CRE & CRC Sufficiency Tests
# ==============================================================================
w <- read.csv("data/cornwell_rupert_wages.csv")
n_w <- 595L; T_w <- 7L
w$exp2 <- (w$exp^2) / 100
w$south_n   <- as.numeric(w$south == "yes")
w$smsa_n    <- as.numeric(w$smsa == "yes")
w$married_n <- as.numeric(w$married == "yes")
w$union_n   <- as.numeric(w$union == "yes")
w$bluecol_n <- as.numeric(w$bluecol == "yes")
w$fem_n     <- as.numeric(w$sex == "female")
w$black_n   <- as.numeric(w$black == "yes")

Y_w <- matrix(w$lwage, n_w, T_w, byrow = TRUE)
Z_t <- matrix(rep(seq_len(T_w), each = n_w), n_w, T_w)
Z_wks <- matrix(w$wks, n_w, T_w, byrow = TRUE)

# Unit means of time-varying covariates + time-invariant observables (ed, fem, black)
unit_mean <- function(v, n, T_len) rowMeans(matrix(v, n, T_len, byrow = TRUE))
M_cr <- cbind(
  1,
  exp_bar = unit_mean(w$exp, n_w, T_w),
  wks_bar = unit_mean(w$wks, n_w, T_w),
  south_bar = unit_mean(w$south_n, n_w, T_w),
  smsa_bar  = unit_mean(w$smsa_n, n_w, T_w),
  mar_bar   = unit_mean(w$married_n, n_w, T_w),
  union_bar = unit_mean(w$union_n, n_w, T_w),
  blue_bar  = unit_mean(w$bluecol_n, n_w, T_w),
  ind_bar   = unit_mean(w$ind, n_w, T_w),
  ed        = unit_mean(w$ed, n_w, T_w),
  fem       = unit_mean(w$fem_n, n_w, T_w),
  black     = unit_mean(w$black_n, n_w, T_w)
)

X_w_fe  <- as.matrix(w[, c("exp", "exp2", "wks", "south_n", "smsa_n", "married_n", "union_n", "bluecol_n", "ind")])
X_w_hip <- as.matrix(w[, c("exp2", "wks", "south_n", "smsa_n", "married_n", "union_n", "bluecol_n", "ind")])

wks_ok <- apply(Z_wks, 1L, sd) > 0
w_wks <- w[rep(wks_ok, each = T_w), ]
X_w_wks <- as.matrix(w_wks[, c("exp", "exp2", "south_n", "smsa_n", "married_n", "union_n", "bluecol_n", "ind")])

m1a <- run_mundlak_test(Y_w, X_w_fe, M_cr, NULL)
m1b <- run_mundlak_test(Y_w, X_w_hip, M_cr, Z_t)
m1c <- run_mundlak_test(Y_w[wks_ok, ], X_w_wks, M_cr[wks_ok, ], Z_wks[wks_ok, ])

cat("=== 1. CORNWELL-RUPERT (1988) MUNDLAK CRE / CRC TESTS ===\n")
print_m("M1A. PSID Mundlak Intercept Sufficiency (H0: gamma0_i = M_i'pi)", m1a)
print_m("M1B. PSID Mundlak HIP Trend Sufficiency (H0: gamma1_i = M_i'pi)", m1b)
print_m("M1C. PSID Mundlak Weeks CRC Sufficiency (H0: gamma1_i = M_i'pi)", m1c)

# ==============================================================================
# 2. Arellano & Bond (1991) UK Firms: Mundlak CRE & CRC Sufficiency Tests
# ==============================================================================
e <- read.csv("data/arellano_bond_empluk.csv")
e_bal <- e[e$year %in% 1977:1982, ]
firms_ok <- names(which(table(e_bal$firm) == 6L))
e_bal <- e_bal[e_bal$firm %in% firms_ok, ]
e_bal <- e_bal[order(e_bal$firm, e_bal$year), ]
n_e <- length(firms_ok); T_e <- 6L
e_bal$lemp <- log(e_bal$emp); e_bal$lwage <- log(e_bal$wage)
e_bal$lcap <- log(e_bal$capital); e_bal$lout <- log(e_bal$output)
yr_dum <- stats::model.matrix(~ factor(year), data = e_bal)[, -1L, drop = FALSE]

Y_e <- matrix(e_bal$lemp, n_e, T_e, byrow = TRUE)
Z_e_wage <- matrix(e_bal$lwage, n_e, T_e, byrow = TRUE)
Z_e_cap  <- matrix(e_bal$lcap,  n_e, T_e, byrow = TRUE)

firm_sec <- e_bal$sector[seq(1L, nrow(e_bal), by = T_e)]
sec_dum <- stats::model.matrix(~ factor(firm_sec))[, -1L, drop = FALSE]
M_ab <- cbind(
  1,
  lwage_bar = rowMeans(Z_e_wage),
  lcap_bar  = rowMeans(Z_e_cap),
  lout_bar  = rowMeans(matrix(e_bal$lout, n_e, T_e, byrow = TRUE)),
  sec_dum
)

X_e_fe   <- cbind(lwage = e_bal$lwage, lcap = e_bal$lcap, lout = e_bal$lout, yr_dum)
X_e_wage <- cbind(lcap = e_bal$lcap, lout = e_bal$lout, yr_dum)
X_e_cap  <- cbind(lwage = e_bal$lwage, lout = e_bal$lout, yr_dum)

m2a <- run_mundlak_test(Y_e, X_e_fe,   M_ab, NULL)
m2b <- run_mundlak_test(Y_e, X_e_wage, M_ab, Z_e_wage)
m2c <- run_mundlak_test(Y_e, X_e_cap,  M_ab, Z_e_cap)

cat("=== 2. ARELLANO-BOND (1991) MUNDLAK CRE / CRC TESTS ===\n")
print_m("M2A. UK Firms Mundlak FE Sufficiency    (H0: gamma0_i = M_i'pi)", m2a)
print_m("M2B. UK Firms Mundlak Wage CRC Suff.    (H0: gamma1_i = M_i'pi)", m2b)
print_m("M2C. UK Firms Mundlak Capital CRC Suff. (H0: gamma1_i = M_i'pi)", m2c)

# ==============================================================================
# 3. Callaway & Sant'Anna (2021) / Wooldridge (2021) Two-Way Mundlak `mpdta`
#    n = 500 US counties, T = 5 years (2003-2007), 4 cohorts (0, 2004, 2006, 2007)
# ==============================================================================
load("data/mpdta.rda")
mp <- mpdta[order(mpdta$countyreal, mpdta$year), ]
n_m <- 500L; T_m <- 5L
Y_m <- matrix(mp$lemp, n_m, T_m, byrow = TRUE)
Z_mt <- matrix(rep(seq_len(T_m), each = n_m), n_m, T_m)

# Year dummies + all 7 Wooldridge (2021) ETWFE cohort x post-treatment indicators:
# cohort 2004 x {2004,2005,2006,2007} (4), cohort 2006 x {2006,2007} (2), cohort 2007 x {2007} (1)
yr_m <- stats::model.matrix(~ factor(year), data = mp)[, -1L, drop = FALSE]
etwfe_post <- cbind(
  d04_04 = as.numeric(mp$first.treat == 2004 & mp$year == 2004),
  d04_05 = as.numeric(mp$first.treat == 2004 & mp$year == 2005),
  d04_06 = as.numeric(mp$first.treat == 2004 & mp$year == 2006),
  d04_07 = as.numeric(mp$first.treat == 2004 & mp$year == 2007),
  d06_06 = as.numeric(mp$first.treat == 2006 & mp$year == 2006),
  d06_07 = as.numeric(mp$first.treat == 2006 & mp$year == 2007),
  d07_07 = as.numeric(mp$first.treat == 2007 & mp$year == 2007)
)
X_m <- cbind(yr_m, etwfe_post)

# Unit-level Two-Way Mundlak predictors: cohort indicators + county log population (lpop)
c_first <- mp$first.treat[seq(1L, nrow(mp), by = T_m)]
c_lpop  <- mp$lpop[seq(1L, nrow(mp), by = T_m)]
M_twm <- cbind(
  1,
  g2004 = as.numeric(c_first == 2004),
  g2006 = as.numeric(c_first == 2006),
  g2007 = as.numeric(c_first == 2007),
  lpop  = c_lpop
)

# Also run simple homogeneous-trend test (no cohort-specific trends vs county trends) and TWM trend test
m3a <- run_mundlak_test(Y_m, X_m, M_twm, NULL)
m3b <- run_mundlak_test(Y_m, X_m, M_twm, Z_mt)

# Also compare with PY08 & BW13 & AS23 on M3B (within-cohort parallel trends!)
# Residualize X_m and M_twm * t via null/alt for competitors on county trends
# First check standard homogeneous county trends (controlling for X_m) using competitors_slopes
Y_m_dd <- Y_m - rowMeans(Y_m)
# Partial out X_m using unrestricted unit-trend FE
Z_mt_dd <- Z_mt - rowMeans(Z_mt); U_mt <- Z_mt_dd / sqrt(rowSums(Z_mt_dd^2))
proj_mt <- function(Mat) { Mdd <- Mat - rowMeans(Mat); Mdd - rowSums(Mdd * U_mt) * U_mt }
X_m_list <- lapply(seq_len(ncol(X_m)), function(k) matrix(X_m[, k], n_m, T_m, byrow = TRUE))
XM_mt <- do.call(cbind, lapply(X_m_list, function(Xk) as.vector(t(proj_mt(Xk)))))
f_mt <- qr_ols_ssr(XM_mt, as.vector(t(proj_mt(Y_m))))
qrXM <- qr(XM_mt); pivM <- qrXM$pivot[seq_len(f_mt$rank)]
Y_m_nox <- Y_m
for (j in seq_len(f_mt$rank)) Y_m_nox <- Y_m_nox - f_mt$coef[j] * X_m_list[[pivM[j]]]
cp_m3b <- competitors_slopes(Y_m_nox, Z_mt)

cat("=== 3. CALLAWAY-SANT'ANNA / WOOLDRIDGE (2021) TWO-WAY MUNDLAK (mpdta, n=500, T=5) ===\n")
print_m("M3A. mpdta TWM County FE Sufficiency    (H0: gamma0_i = gamma_{g} + pi*lpop)", m3a)
print_m("M3B. mpdta TWM Parallel Trends          (H0: gamma1_i = gamma1_{g} + pi1*lpop)", m3b)
cat(sprintf("  M3B competitors (homog. trends): AS23 z=%.2f (p=%.3g) | PY08 z=%.2f (p=%.3g) | BW13 z=%.1f\n\n",
    cp_m3b["z_AS23"], pnorm(cp_m3b["z_AS23"], lower.tail = FALSE),
    cp_m3b["z_PY08"], pnorm(cp_m3b["z_PY08"], lower.tail = FALSE),
    cp_m3b["z_BW13"]))

saveRDS(list(m1a = m1a, m1b = m1b, m1c = m1c, m2a = m2a, m2b = m2b, m2c = m2c,
             m3a = m3a, m3b = m3b, cp_m3b = cp_m3b),
        file = "mundlak_results.rds")
