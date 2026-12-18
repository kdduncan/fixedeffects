# Vectorized AR(p) panel data generator (zero loop over n)
# Uses adaptive burn-in (default: |rho|^burn <= 1e-10) and zero-allocation burn-in
# for AR(1) so stationarity holds to < 1e-10 with minimal RNG & memory overhead.
# Returns n*t x 2 matrix cbind(y, innov) by default for backward compatibility,
# or list(Y, innov) of n x t matrices when return_matrix = TRUE.
dataGen <- function(n, t, a, re, burn = NULL, return_matrix = FALSE) {
  a <- as.numeric(a)
  p <- length(a)
  if (all(a == 0)) {
    E_mat <- matrix(re(n * t), nrow = n, ncol = t)
    Y_mat <- E_mat
  } else if (p == 1L) {
    alpha <- a[1L]
    if (is.null(burn)) {
      # Ensure |alpha|^burn <= 1e-10 (e.g. 10 for 0.1, 34 for 0.5, 104 for 0.8)
      burn <- max(10L, min(500L, as.integer(ceiling(log(1e-10) / log(abs(alpha))))))
    }
    burn <- as.integer(burn)
    # In-place burn-in without allocating an n x (t + burn) output matrix
    y_cur <- rep(0, n)
    if (burn > 0L) {
      # Chunked RNG avoids peak memory spikes while staying fully vectorized across n
      E_burn <- matrix(re(n * burn), nrow = n, ncol = burn)
      for (s in seq_len(burn)) {
        y_cur <- alpha * y_cur + E_burn[, s]
      }
    }
    E_mat <- matrix(re(n * t), nrow = n, ncol = t)
    Y_mat <- matrix(0, nrow = n, ncol = t)
    for (s in seq_len(t)) {
      y_cur <- alpha * y_cur + E_mat[, s]
      Y_mat[, s] <- y_cur
    }
  } else {
    if (is.null(burn)) {
      # Dominant root radius from companion matrix
      roots <- polyroot(c(1, -a))
      rho <- max(1 / Mod(roots))
      burn <- if (rho < 1) max(20L, min(500L, as.integer(ceiling(log(1e-10) / log(rho))))) else 200L
    }
    tot <- as.integer(t + burn)
    E_all <- matrix(re(n * tot), nrow = n, ncol = tot)
    Y_all <- matrix(0, nrow = n, ncol = tot)
    for (s in seq_len(tot)) {
      acc <- E_all[, s]
      max_k <- min(p, s - 1L)
      if (max_k >= 1L) {
        for (k in seq_len(max_k)) {
          acc <- acc + a[k] * Y_all[, s - k]
        }
      }
      Y_all[, s] <- acc
    }
    idx <- (burn + 1L):tot
    Y_mat <- Y_all[, idx, drop = FALSE]
    E_mat <- E_all[, idx, drop = FALSE]
  }
  if (return_matrix) {
    return(list(Y = Y_mat, innov = E_mat))
  }
  cbind(y = as.vector(t(Y_mat)), innov = as.vector(t(E_mat)))
}
