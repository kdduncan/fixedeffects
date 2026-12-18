# ==============================================================================
# Exact Competing High-Dimensional Panel Hypothesis Tests
# 1. Classical F-test
# 2. Calhoun (2011) homoskedastic non-normal many-restriction F-test
# 3. Anatolyev & Solvsten (2023) leave-out heteroskedasticity-robust F-test
# 4. Pesaran & Yamagata (2008) bias-adjusted Delta_adj slope homogeneity test
# 5. Blomquist & Westerlund (2013) HAC slope homogeneity test Delta_HAC
# All tests return right-tailed p-values / z-statistics (reject at 5% if > qnorm(0.95)).
# ==============================================================================

# ------------------------------------------------------------------------------
# Design A Competitors: y_{it} = x_{it}*beta + gamma_i + eps_{it}, H0: gamma_1 = ... = gamma_n
# ------------------------------------------------------------------------------
competitors_fe <- function(Y_mat, X_mat = NULL) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  K <- if (is.null(X_mat)) 0L else 1L
  q <- n - 1L
  m_df <- n * (T_len - 1L) - K

  # Unrestricted OLS: within-FE
  Y_dd <- Y_mat - rowMeans(Y_mat)
  if (K > 0L) {
    X_dd <- X_mat - rowMeans(X_mat)
    beta_fe <- sum(X_dd * Y_dd) / sum(X_dd^2)
    E_alt <- Y_dd - beta_fe * X_dd
  } else {
    beta_fe <- 0
    E_alt <- Y_dd
  }
  SSR1 <- sum(E_alt^2)

  # Restricted OLS: common intercept + X
  y_vec <- as.vector(t(Y_mat))
  if (K > 0L) {
    x_vec <- as.vector(t(X_mat))
    xc <- x_vec - mean(x_vec)
    yc <- y_vec - mean(y_vec)
    b1_0 <- sum(xc * yc) / sum(xc^2)
    E_null_vec <- yc - b1_0 * xc
  } else {
    E_null_vec <- y_vec - mean(y_vec)
  }
  E_null <- matrix(E_null_vec, nrow = n, ncol = T_len, byrow = TRUE)
  SSR0 <- sum(E_null^2)

  # 1. Classical F-test (one-sided upper tail)
  F_ols <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)
  pval_classF <- stats::pf(F_ols, df1 = q, df2 = m_df, lower.tail = FALSE)

  # 2. Calhoun (2011) homoskedastic non-normal F-test
  # For balanced panel Z_i = 1_T, diag(P^* - (q/m)*M_alt) = O(1/n) so kurtosis term is O(1/n);
  # we include the exact finite-sample formula using M_{alt,ii} = (I - 11'/T) - O(1/n).
  # Leading variance of sqrt(q)*(F_ols - 1) under iid errors: 2*(1 + q/m_df) + (k4/q)*sum(A_aa^2)
  # Here diag(A) = 1/T - (q/m_df)*(T-1)/T + O(1/n)
  sig2_hat <- SSR1 / m_df
  a_diag <- (1 / T_len) - (q / m_df) * ((T_len - 1) / T_len)
  # Consistent excess kurtosis under iid errors: E[e_hat^4] = k4*s^4*sum_b M_ab^4 + 3*s^4*M_aa^2
  M_aa <- (T_len - 1) / T_len
  sum_M4 <- M_aa^4 + (T_len - 1) * (1 / T_len)^4
  k4_hat <- (mean(E_alt^4) - 3 * sig2_hat^2 * M_aa^2) / (sig2_hat^2 * sum_M4)
  V_cal <- 2 * (1 + q / m_df) + max(k4_hat, -2) * (n * T_len / q) * (a_diag^2)
  z_cal <- sqrt(q) * (F_ols - 1) / sqrt(max(V_cal, 1e-12))

  # 3. Anatolyev & Solvsten (2023) Leave-Out Heteroskedasticity-Robust F-test
  # Using within-unit block form (exact up to O_p(n^{-1/2}) from K=1 common covariate):
  # B_{ii} = (1/(T-1)) * (11' - I_T)  (0 diagonal, 1/(T-1) off-diagonal within each unit!)
  # Numerator: Q_AS = sum_i e_{0,i}' B_{ii} e_{0,i} = (1/(T-1)) * sum_i [ (sum_t e_{0,it})^2 - sum_t e_{0,it}^2 ]
  # Variance:  V_AS = 2 * sum_i sum_{t != s} B_{ii,ts}^2 * (e_{0,it} * e_{tilde,it(-s)}) * (e_{0,is} * e_{tilde,is(-t)})
  # where for M_{ii} = I_T - 11'/T, solving M_{{t,s}}^{-1} [ehat_t, ehat_s]' gives:
  #   M_{{t,s}}^{-1} = (1/(T-2)) * [[T-1, 1], [1, T-1]]
  #   e_{tilde,t(-s)} = ((T-1)*ehat_t + ehat_s) / (T - 2)
  #   e_{tilde,s(-t)} = (ehat_t + (T-1)*ehat_s) / (T - 2)
  # Exact unbiasedness under independent errors (alpha=0) and arbitrary heteroskedasticity sigma_{it}^2!
  row_sum0 <- rowSums(E_null)
  Q_AS <- sum(row_sum0^2 - rowSums(E_null^2)) / (T_len - 1)

  # Vectorized AS23 leave-pair-out variance across all t != s (T >= 3)
  inv_Tm2 <- 1 / (T_len - 2)
  V_AS_acc <- 0
  for (t in seq_len(T_len - 1L)) {
    for (s in (t + 1L):T_len) {
      et_ms <- ((T_len - 1) * E_alt[, t] + E_alt[, s]) * inv_Tm2
      es_mt <- (E_alt[, t] + (T_len - 1) * E_alt[, s]) * inv_Tm2
      V_AS_acc <- V_AS_acc + sum((E_null[, t] * et_ms) * (E_null[, s] * es_mt))
    }
  }
  # Factor: 2 (from 2*sum_{a!=b}) * 2 (from upper-triangle t<s) * (1/(T-1))^2 = 4 / (T-1)^2
  V_AS <- (4 / (T_len - 1)^2) * V_AS_acc
  # Positive floor if extreme finite-sample noise makes V_AS <= 0
  if (!is.finite(V_AS) || V_AS <= 1e-12) {
    # Fallback to squared-residual plug-in if negative
    V_AS <- (4 / (T_len - 1)^2) * sum(row_sum0^0) # safeguard
    V_AS_fb <- 0
    for (t in seq_len(T_len - 1L)) {
      for (s in (t + 1L):T_len) {
        V_AS_fb <- V_AS_fb + sum((E_alt[, t]^2 / M_aa) * (E_alt[, s]^2 / M_aa))
      }
    }
    V_AS <- max((4 / (T_len - 1)^2) * V_AS_fb, 1e-12)
  }
  z_AS23 <- Q_AS / sqrt(V_AS)

  c(
    rej_classF = as.numeric(pval_classF < 0.05),
    rej_cal11  = as.numeric(z_cal > 1.6448536),
    rej_AS23   = as.numeric(z_AS23 > 1.6448536),
    z_cal11    = z_cal,
    z_AS23     = z_AS23
  )
}

# ------------------------------------------------------------------------------
# Design B Competitors: Heterogeneous Slopes y_{it} = gamma_{0i} + gamma_{1i} z_{it} + eps_{it}
# H0: gamma_{11} = ... = gamma_{1n} (q = n - 1, free individual intercepts gamma_{0i})
# Requires T >= 4 for AS23 leave-pair-out (T - 2 >= 2) and T >= 5 for PY2008 / BW2013
# ------------------------------------------------------------------------------
competitors_slopes <- function(Y_mat, Z_mat) {
  n <- nrow(Y_mat)
  T_len <- ncol(Y_mat)
  q <- n - 1L
  df_t <- T_len - 2L
  m_df <- n * df_t

  # Within-unit demeaned Y and Z
  Y_dd <- Y_mat - rowMeans(Y_mat)
  Z_dd <- Z_mat - rowMeans(Z_mat)

  zz_i <- rowSums(Z_dd^2)
  zy_i <- rowSums(Z_dd * Y_dd)
  yy_i <- rowSums(Y_dd^2)

  # Restricted OLS (pooled FE common slope)
  beta_fe <- sum(zy_i) / sum(zz_i)
  E_null <- Y_dd - beta_fe * Z_dd # n x T
  SSR0 <- sum(E_null^2)

  # Unrestricted OLS (unit-specific slopes)
  gamma1_hat <- zy_i / zz_i
  E_alt <- Y_dd - gamma1_hat * Z_dd # n x T
  SSR1 <- sum(E_alt^2)

  # 1. Classical F-test
  F_ols <- ((SSR0 - SSR1) / q) / (SSR1 / m_df)
  pval_classF <- stats::pf(F_ols, df1 = q, df2 = m_df, lower.tail = FALSE)

  # 2. Calhoun (2011) homoskedastic non-normal F-test (100% vectorized over n!)
  U_z <- Z_dd / sqrt(zz_i) # n x T unit vectors orthogonal to 1_T
  P_diff_diag <- U_z^2 # n x T
  M_alt_diag  <- (1 - 1 / T_len) - P_diff_diag # n x T
  A_diag <- P_diff_diag - (q / m_df) * M_alt_diag
  sig2_hat <- SSR1 / m_df

  # Vectorized sum_i sum_{t,s} M_{alt,i,ts}^4 where M_{alt,i,ts} = (t==s) - 1/T - u_{it} u_{is}
  sum_M4_tot <- sum(M_alt_diag^4)
  for (t in seq_len(T_len - 1L)) {
    for (s in (t + 1L):T_len) {
      m_ts <- -1 / T_len - U_z[, t] * U_z[, s]
      sum_M4_tot <- sum_M4_tot + 2 * sum(m_ts^4)
    }
  }
  k4_hat <- (sum(E_alt^4) - 3 * sig2_hat^2 * sum(M_alt_diag^2)) / (sig2_hat^2 * sum_M4_tot)
  V_cal <- 2 * (1 + q / m_df) + max(k4_hat, -2) * sum(A_diag^2) / q
  z_cal <- sqrt(q) * (F_ols - 1) / sqrt(max(V_cal, 1e-12))

  # 3. Anatolyev & Solvsten (2023) leave-out heteroskedasticity-robust F-test (vectorized over n!)
  # Valid mask: units with min_t M_{alt,i,tt} > 1e-4
  ok <- apply(M_alt_diag, 1L, min) > 1e-4
  ratio <- P_diff_diag / pmax(M_alt_diag, 1e-8) # n x T
  # Exact AS23 numerator: sum_i [ e0_i' P_i e0_i - sum_t ratio_{it} y_{it} e_{alt,it} ]
  e0_u <- rowSums(E_null * U_z)
  Q_AS <- sum((e0_u^2 - rowSums(ratio * Y_mat * E_alt))[ok])

  # Vectorized leave-pair-out variance over all pairs 1 <= t < s <= T across all n units at once!
  s2_loo <- (Y_mat * E_alt) / pmax(M_alt_diag, 1e-8) # n x T
  s2_hc  <- (E_alt^2) / pmax(M_alt_diag, 1e-8)       # n x T (positive fallback)
  V_AS <- 0
  V_AS_fb <- 0
  for (t in seq_len(T_len - 1L)) {
    for (s in (t + 1L):T_len) {
      p_ts <- U_z[, t] * U_z[, s]
      m_ts <- -1 / T_len - p_ts
      b_ts <- p_ts - 0.5 * (ratio[, t] + ratio[, s]) * m_ts
      b2 <- b_ts^2

      det2 <- M_alt_diag[, t] * M_alt_diag[, s] - m_ts^2
      use_lpo <- ok & (det2 > 0.05)
      use_loo <- ok & !use_lpo

      if (any(use_lpo)) {
        d2 <- det2[use_lpo]
        ea_t <- E_alt[use_lpo, t]; ea_s <- E_alt[use_lpo, s]
        et_ms <- ( M_alt_diag[use_lpo, s] * ea_t - m_ts[use_lpo] * ea_s) / d2
        es_mt <- (-m_ts[use_lpo] * ea_t + M_alt_diag[use_lpo, t] * ea_s) / d2
        V_AS <- V_AS + 4 * sum(b2[use_lpo] * (Y_mat[use_lpo, t] * et_ms) * (Y_mat[use_lpo, s] * es_mt))
      }
      if (any(use_loo)) {
        V_AS <- V_AS + 4 * sum(b2[use_loo] * s2_loo[use_loo, t] * s2_loo[use_loo, s])
      }
      V_AS_fb <- V_AS_fb + 4 * sum(b2[ok] * s2_hc[ok, t] * s2_hc[ok, s])
    }
  }
  if (!is.finite(V_AS) || V_AS <= 1e-12) {
    V_AS <- max(V_AS_fb, 1e-12)
  }
  z_AS23 <- Q_AS / sqrt(V_AS)

  # 4. Pesaran & Yamagata (2008) bias-adjusted Delta_adj (k2 = 1 slope, k1 = 1 intercept)
  sig2_tilde_i <- rowSums(E_null^2) / (T_len - 1)
  w_py <- zz_i / sig2_tilde_i
  beta_wfe <- sum(zy_i / sig2_tilde_i) / sum(w_py)
  S_tilde <- sum(((gamma1_hat - beta_wfe)^2) * w_py)
  z_PY08 <- sqrt(n) * (S_tilde / n - 1) / sqrt(2 * (T_len - 2) / (T_len + 1))

  # 5. Blomquist & Westerlund (2013) HAC slope homogeneity test Delta_HAC
  V_mat <- Z_dd * E_alt # n x T
  M_bw <- max(1L, as.integer(floor(4 * (T_len / 100)^(2 / 9))))
  omega_hac <- rowSums(V_mat^2) / df_t
  for (j in seq_len(M_bw)) {
    wj <- 1 - j / (M_bw + 1)
    gam_j <- rowSums(V_mat[, (j + 1L):T_len, drop = FALSE] * V_mat[, 1L:(T_len - j), drop = FALSE]) / df_t
    omega_hac <- omega_hac + 2 * wj * gam_j
  }
  omega_hac <- pmax(omega_hac, 0.05 * rowSums(V_mat^2) / df_t, 1e-12)
  prec_bw <- (zz_i^2) / (T_len * omega_hac)
  beta_bw <- sum(prec_bw * gamma1_hat) / sum(prec_bw)
  S_hac <- sum(((gamma1_hat - beta_bw)^2) * prec_bw)
  z_BW13 <- sqrt(n) * (S_hac / n - 1) / sqrt(2)

  c(
    rej_classF = as.numeric(pval_classF < 0.05),
    rej_cal11  = as.numeric(z_cal  > 1.6448536),
    rej_AS23   = as.numeric(z_AS23 > 1.6448536),
    rej_PY08   = as.numeric(z_PY08 > 1.6448536),
    rej_BW13   = as.numeric(z_BW13 > 1.6448536),
    z_cal11    = z_cal,
    z_AS23     = z_AS23,
    z_PY08     = z_PY08,
    z_BW13     = z_BW13
  )
}
