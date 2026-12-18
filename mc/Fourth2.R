# Exact cross-product fourth moment E[eps_{it} eps_{is} eps_{iu} eps_{iv}]
# Fixes the t_max vs t_min shift bug in the original Fourth.2 and uses
# exact closed-form vectorized formulas for AR(1) and fast MA weights for AR(p).
Fourth.2 <- function(t, s, u, v, Snd, Frth, ar, MA = NULL, lag.max = 250L) {
  ar <- as.numeric(ar)
  if (all(ar == 0)) {
    g <- function(h) if (h == 0) Snd else 0
    diag_sum <- if (t == s && s == u && u == v) 1 else 0
    return((Frth - 3 * Snd^2) * diag_sum +
             g(t - s) * g(u - v) + g(t - u) * g(s - v) + g(t - v) * g(s - u))
  }

  if (length(ar) == 1L) {
    a <- ar[1L]
    c2 <- Snd / (1 - a^2)
    t_min <- min(t, s, u, v)
    diag_sum <- a^((t + s + u + v) - 4 * t_min) / (1 - a^4)
    pair_sum <- c2^2 * (
      a^(abs(t - s) + abs(u - v)) +
      a^(abs(t - u) + abs(s - v)) +
      a^(abs(t - v) + abs(s - u))
    )
    return((Frth - 3 * Snd^2) * diag_sum + pair_sum)
  }

  ord <- sort(c(t, s, u, v))
  d <- ord - ord[1L] # exact shifts t_r - t_min >= 0
  if (is.null(MA)) {
    MA <- c(1, stats::ARMAtoMA(ar = ar, lag.max = lag.max))
  }
  M <- length(MA)
  idx <- seq_len(M - d[4L])
  diag_sum <- sum(MA[idx + d[1L]] * MA[idx + d[2L]] * MA[idx + d[3L]] * MA[idx + d[4L]])
  gam <- function(h) {
    h <- abs(h)
    Snd * sum(MA[seq_len(M - h)] * MA[(1L + h):M])
  }
  pair_sum <- gam(ord[1L] - ord[2L]) * gam(ord[3L] - ord[4L]) +
              gam(ord[1L] - ord[3L]) * gam(ord[2L] - ord[4L]) +
              gam(ord[1L] - ord[4L]) * gam(ord[2L] - ord[3L])
  (Frth - 3 * Snd^2) * diag_sum + pair_sum
}

# Pure vectorized T x T x T x T fourth-moment tensor for stationary AR(p)
FourthTensor <- function(T_len, sigmasq, mu4, ar, lag.max = 250L) {
  ar <- as.numeric(ar)
  T_len <- as.integer(T_len)
  idx <- seq_len(T_len)
  tt <- rep(idx, times = T_len^3)
  ss <- rep(rep(idx, each = T_len), times = T_len^2)
  uu <- rep(rep(idx, each = T_len^2), times = T_len)
  vv <- rep(idx, each = T_len^3)

  if (all(ar == 0)) {
    d_eq <- as.numeric(tt == ss & ss == uu & uu == vv)
    p1 <- as.numeric(tt == ss & uu == vv)
    p2 <- as.numeric(tt == uu & ss == vv)
    p3 <- as.numeric(tt == vv & ss == uu)
    vals <- (mu4 - 3 * sigmasq^2) * d_eq + sigmasq^2 * (p1 + p2 + p3)
    return(array(vals, dim = c(T_len, T_len, T_len, T_len)))
  }

  if (length(ar) == 1L) {
    a <- ar[1L]
    c2 <- sigmasq / (1 - a^2)
    t_min <- pmin(tt, ss, uu, vv)
    diag_sum <- a^((tt + ss + uu + vv) - 4 * t_min) / (1 - a^4)
    pair_sum <- c2^2 * (
      a^(abs(tt - ss) + abs(uu - vv)) +
      a^(abs(tt - uu) + abs(ss - vv)) +
      a^(abs(tt - vv) + abs(ss - uu))
    )
    vals <- (mu4 - 3 * sigmasq^2) * diag_sum + pair_sum
    return(array(vals, dim = c(T_len, T_len, T_len, T_len)))
  }

  MA <- c(1, stats::ARMAtoMA(ar = ar, lag.max = lag.max))
  vals <- vapply(seq_along(tt), function(k) {
    Fourth.2(tt[k], ss[k], uu[k], vv[k], sigmasq, mu4, ar, MA = MA)
  }, numeric(1L))
  array(vals, dim = c(T_len, T_len, T_len, T_len))
}