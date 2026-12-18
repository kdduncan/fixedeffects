# Exact normalized autocovariance matrix \tilde{\Gamma}(\alpha) (sigma_eta^2 = 1)
# Uses closed form for AR(1) and exact Yule-Walker solution for general AR(p).
VarCov <- function(t, a) {
  a <- as.numeric(a)
  p <- length(a)
  if (all(a == 0)) {
    return(diag(t))
  }
  if (p == 1L) {
    return(toeplitz(a^(0:(t - 1L)) / (1 - a^2)))
  }
  # Exact Yule-Walker system for AR(p) normalized autocovariances (sigma_eta^2 = 1)
  # Solve for gamma_0, ..., gamma_p via companion-matrix / linear Yule-Walker equations
  M <- matrix(0, nrow = p + 1L, ncol = p + 1L)
  rhs <- c(1, rep(0, p))
  M[1L, 1L] <- 1
  for (k in seq_len(p)) {
    M[1L, k + 1L] <- -a[k]
  }
  for (h in seq_len(p)) {
    M[h + 1L, h + 1L] <- 1
    for (k in seq_len(p)) {
      lag_idx <- abs(h - k) + 1L
      M[h + 1L, lag_idx] <- M[h + 1L, lag_idx] - a[k]
    }
  }
  gam <- as.numeric(solve(M, rhs))
  if (t > p + 1L) {
    gam <- c(gam, numeric(t - p - 1L))
    for (h in (p + 1L):(t - 1L)) {
      gam[h + 1L] <- sum(a * gam[h:(h - p + 1L)])
    }
  }
  toeplitz(gam[seq_len(t)])
}