# Fast AR(1) parameter estimators operating directly on n x T panel matrices:
# 1. a.est.hansen: Feasible sample-map bias-corrected estimator \tilde{\alpha}^{\infty} (Proposition 3.2(ii))
# 2. a.est.qml:    Within-transformed profiled Gaussian QML / REML \hat{\alpha}_{QML} (Proposition 3.3)
# 3. a.est:        Backward-compatible wrapper.

.demean_panel <- function(Y_mat, M_Z = NULL) {
  if (is.null(M_Z)) {
    return(Y_mat - rowMeans(Y_mat))
  }
  Y_mat %*% M_Z
}

# Hansen (2007) bias-corrected AR(1) estimator via exact sample-map inversion
a.est.hansen <- function(Y_mat, M_Z = NULL, lower = -0.98, upper = 0.98) {
  T_len <- ncol(Y_mat)
  if (is.null(M_Z)) {
    M_Z <- diag(T_len) - matrix(1 / T_len, T_len, T_len)
  }
  E_dd <- .demean_panel(Y_mat, M_Z)
  lead <- E_dd[, 2L:T_len, drop = FALSE]
  lag  <- E_dd[, 1L:(T_len - 1L), drop = FALSE]
  a_ols <- sum(lead * lag) / sum(lag^2)

  H <- abs(outer(seq_len(T_len), seq_len(T_len), "-"))
  idx_lead <- cbind(2L:T_len, 1L:(T_len - 1L))
  idx_lag  <- cbind(1L:(T_len - 1L), 1L:(T_len - 1L))

  # Scale factor 1/(1-a^2) cancels in the ratio, so use correlation matrix alpha^H directly
  alpha_T <- function(alpha) {
    V <- M_Z %*% (alpha^H) %*% M_Z
    sum(V[idx_lead]) / sum(V[idx_lag])
  }

  f_lo <- alpha_T(lower) - a_ols
  f_hi <- alpha_T(upper) - a_ols
  if (is.finite(f_lo) && is.finite(f_hi) && f_lo * f_hi <= 0) {
    return(stats::uniroot(function(x) alpha_T(x) - a_ols, lower = lower, upper = upper, tol = 1e-10)$root)
  }
  stats::optimize(function(x) (alpha_T(x) - a_ols)^2, interval = c(lower, upper), tol = 1e-10)$minimum
}

# Within-transformed profiled Gaussian QML / REML estimator (Proposition 3.3)
# Always exists on [lower, upper], consistent under non-Gaussian errors, and lower variance.
a.est.qml <- function(Y_mat, Z = NULL, Q = NULL, lower = -0.98, upper = 0.98) {
  T_len <- ncol(Y_mat)
  if (is.null(Q)) {
    if (is.null(Z)) {
      Z <- matrix(1, nrow = T_len, ncol = 1L)
    }
    L_dim <- ncol(Z)
    Q <- qr.Q(qr(Z), complete = TRUE)[, (L_dim + 1L):T_len, drop = FALSE]
  }
  df_t <- ncol(Q)
  U <- Y_mat %*% Q
  S_u <- crossprod(U) / nrow(Y_mat) # (T-L) x (T-L) sufficient statistic

  # Closed-form exact solution when T = 3, L = 1 (df_t = 2, S_u is 2x2)!
  # Wait: for general T, L, use precomputed lag matrix H and scale-invariant R(a) = a^H
  H <- abs(outer(seq_len(T_len), seq_len(T_len), "-"))
  tQ <- t(Q)

  obj <- function(alpha) {
    V <- tQ %*% (alpha^H) %*% Q
    if (df_t == 2L) {
      # Direct 2x2 determinant & inverse (no chol/solve overhead!)
      detV <- V[1L, 1L] * V[2L, 2L] - V[1L, 2L] * V[2L, 1L]
      if (!is.finite(detV) || detV <= 0) return(1e12)
      sig2 <- (V[2L, 2L] * S_u[1L, 1L] - 2 * V[1L, 2L] * S_u[1L, 2L] + V[1L, 1L] * S_u[2L, 2L]) / (2 * detV)
      if (!is.finite(sig2) || sig2 <= 0) return(1e12)
      return(log(detV) + 2 * log(sig2))
    }
    R_chol <- chol(V)
    logdetV <- 2 * sum(log(diag(R_chol)))
    Vinv <- chol2inv(R_chol)
    sig2 <- sum(Vinv * S_u) / df_t
    if (!is.finite(sig2) || sig2 <= 0) return(1e12)
    logdetV + df_t * log(sig2)
  }

  stats::optimize(obj, interval = c(lower, upper), tol = 1e-10)$minimum
}

# Backward-compatible wrapper (fast, no lm(Y ~ W.alt - 1))
a.est <- function(Y, t, W.null = NULL, W.alt = NULL, method = c("qml", "hansen")) {
  method <- match.arg(method)
  n <- length(Y) / t
  Y_mat <- matrix(Y, nrow = n, ncol = t, byrow = TRUE)
  if (method == "qml") {
    return(a.est.qml(Y_mat))
  }
  a.est.hansen(Y_mat)
}