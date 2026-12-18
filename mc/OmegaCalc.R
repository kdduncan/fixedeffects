# Exact vectorized computation of bias-correction weights (omega1, omega2, omega3)
# from Proposition 3.4 using innovation weights c_{i,t,m}(alpha).
# Uses exact closed-form infinite tail sums for AR(1) (zero truncation error, O(T^2))
# and fast vectorized MA(infinity) contraction for general AR(p).
OmegaCalcBlock <- function(PZ_list, a, lag.max = 200L) {
  a <- as.numeric(a)
  p <- length(a)
  if (is.matrix(PZ_list)) {
    PZ_list <- list(PZ_list)
  }
  T_len <- nrow(PZ_list[[1L]])
  Tp <- T_len - p
  n_blocks <- length(PZ_list)

  # Lag-polynomial matrix Phi: (T-p) x T
  Phi <- matrix(0, nrow = Tp, ncol = T_len)
  for (row in seq_len(Tp)) {
    t_idx <- row + p
    Phi[row, t_idx] <- 1
    for (k in seq_len(p)) {
      Phi[row, t_idx - k] <- -a[k]
    }
  }

  # Exact closed-form AR(1) path: separates m in {1..T} from geometric tail m <= 0
  if (p == 1L) {
    ar1 <- a[1L]
    # Psi_pos[s, m] = ar1^(s - m) for s >= m, 0 otherwise (T x T)
    diff_sm <- outer(seq_len(T_len), seq_len(T_len), "-")
    Psi_pos <- ifelse(diff_sm >= 0L, ar1^pmax(diff_sm, 0L), 0)
    # Tail vector for m = 0: psi_{s - 0} = ar1^s; for m = -k (k >= 0): ar1^(s + k) = ar1^s * ar1^k
    psi_tail0 <- ar1^(seq_len(T_len))

    # Identity matrix E_pos[t-1, m] = 1{m == t} for t = 2..T ((T-1) x T)
    E_pos <- matrix(0, nrow = Tp, ncol = T_len)
    E_pos[cbind(seq_len(Tp), 2L:T_len)] <- 1

    inv_1a2 <- 1 / (1 - ar1^2)
    inv_1a4 <- 1 / (1 - ar1^4)

    w1_acc <- 0
    w2_acc <- 0
    w3_acc <- 0
    for (i in seq_len(n_blocks)) {
      PL <- Phi %*% PZ_list[[i]]
      C_pos <- E_pos - PL %*% Psi_pos
      v_tail <- as.numeric(-(PL %*% psi_tail0)) # m = 0 weights; tail m <= 0 is v_tail * ar1^k
      w1 <- rowSums(C_pos^2) + (v_tail^2) * inv_1a2
      w3 <- rowSums(C_pos^4) + (v_tail^4) * inv_1a4
      w2 <- 3 * (w1^2 - w3)
      w1_acc <- w1_acc + mean(w1)
      w2_acc <- w2_acc + mean(w2)
      w3_acc <- w3_acc + mean(w3)
    }
    return(c(omega1 = w1_acc / n_blocks, omega2 = w2_acc / n_blocks, omega3 = w3_acc / n_blocks))
  }

  # General AR(p): causal MA(infinity) weights psi_0, ..., psi_{lag.max}
  psi <- if (all(a == 0)) c(1, rep(0, lag.max)) else c(1, stats::ARMAtoMA(ar = a, lag.max = lag.max))
  M_tail <- max(0L, lag.max - T_len)
  ncols <- T_len + M_tail
  Psi_mat <- matrix(0, nrow = T_len, ncol = ncols)
  for (s in seq_len(T_len)) {
    lags <- s - T_len + seq_len(ncols) - 1L
    valid <- which(lags >= 0L & lags < length(psi))
    Psi_mat[s, valid] <- psi[lags[valid] + 1L]
  }

  E_mat <- matrix(0, nrow = Tp, ncol = ncols)
  for (row in seq_len(Tp)) {
    t_idx <- row + p
    E_mat[row, T_len - t_idx + 1L] <- 1
  }

  w1_acc <- 0
  w2_acc <- 0
  w3_acc <- 0
  for (i in seq_len(n_blocks)) {
    PL <- Phi %*% PZ_list[[i]]
    C_mat <- E_mat - PL %*% Psi_mat
    w1 <- rowSums(C_mat^2)
    w3 <- rowSums(C_mat^4)
    w2 <- 3 * (w1^2 - w3)
    w1_acc <- w1_acc + mean(w1)
    w2_acc <- w2_acc + mean(w2)
    w3_acc <- w3_acc + mean(w3)
  }
  c(omega1 = w1_acc / n_blocks, omega2 = w2_acc / n_blocks, omega3 = w3_acc / n_blocks)
}

# Backward-compatible wrapper accepting a full nT x nT projection matrix P.alt
OmegaCalc <- function(n, t, a, P.alt, lag.max = 200L) {
  PZ_list <- lapply(seq_len(n), function(i) {
    idx <- ((i - 1L) * t + 1L):(i * t)
    P.alt[idx, idx, drop = FALSE]
  })
  OmegaCalcBlock(PZ_list, a, lag.max = lag.max)
}