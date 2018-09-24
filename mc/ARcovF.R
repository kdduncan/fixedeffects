ARcovF <- function (ar = numeric(), lag.max = r) {
  p <- length(ar)
  if (!p) 
    stop("empty model supplied")
  if (p > 0) {
    p1 <- p + 1L
    p2.1 <- p + p1
    A <- matrix(0, p1, p2.1)
    ind <- seq_len(p1)
    ind <- as.matrix(expand.grid(ind, ind))[, 2L:1L]
    ind[, 2] <- ind[, 1L] + ind[, 2L] - 1L
    A[ind] <- c(1, -ar)
    A[, 1L:p] <- A[, 1L:p] + A[, p2.1:(p + 2L)]
    rhs <- c(1, rep(0, p))
    ind <- p1:1
    Acf <- solve(A[ind, ind], rhs)
  }
  else Acf <- ar
  if (lag.max > p) {
    xx <- rep(0, max(lag.max-1-p,1))
    Acf <- c(Acf, stats::filter(xx, ar, "recursive", init = rev(Acf)[1:p]))
  }
  Acf <- Acf[1L:lag.max]
  names(Acf) <- 0:(lag.max-1)
  
  Acf
}

# filter(xx,.5,"recursive", init = )