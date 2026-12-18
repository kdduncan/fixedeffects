# ==============================================================================
# Comprehensive Monte Carlo Suite for:
# "Joint Hypothesis Testing over Fixed Effects in Short Panels"
#
# Experiments (all 1,000 replications/cell, 5% one-sided upper-tail level):
#   Exp 1 (Table 1): Moment recovery (Hansen vs QML alpha; Analytical vs Subsample)
#   Exp 2 (Table 2): Head-to-head size in Additive FE with covariate
#                    (Classical F, Calhoun 2011, AS 2023, Naive FGLS, Thm 4.2 FGLS, Cor 4.1 Subsample)
#   Exp 3 (Table 3): Head-to-head size in Heterogeneous Slopes / CRC model
#                    (Classical F, Calhoun 2011, AS 2023, PY 2008, BW 2013, Naive FGLS, Thm 4.2 FGLS)
#   Exp 4 (Table 4): Robustness: AR(2), MA(1) & AR(1)+noise misspecification,
#                    and cross-unit heteroskedasticity stress test
#   Exp 5 (Table 5 & Figs 1-2): Local power curves along n^{-1/4} rate (dense & sparse)
# ==============================================================================

suppressPackageStartupMessages(library(parallel))

source("mc/dataGen.R")
source("mc/VarCov.R")
source("mc/Fourth2.R")
source("mc/OmegaCalc.R")
source("mc/aEst.R")
source("mc/gls_general.R")
source("mc/competitors.R")

re2    <- function(m) stats::rexp(m, rate = 1) - 1
re_t8  <- function(m) stats::rt(m, df = 8)
re_t25 <- function(m) stats::rt(m, df = 25)
re_u   <- function(m) stats::runif(m, -sqrt(3), sqrt(3))

make_re <- function(dist, edf = NA_real_) {
  if (dist == "re2") return(re2)
  if (dist == "rt" && edf == 8)  return(re_t8)
  if (dist == "rt" && edf == 25) return(re_t25)
  stats::rnorm
}

exact_moms <- function(dist, edf = NA_real_) {
  if (dist == "re2") return(c(s2 = 1, m4 = 9))
  if (dist == "rt")  return(c(s2 = edf / (edf - 2), m4 = 3 * edf^2 / ((edf - 2) * (edf - 4))))
  c(s2 = 1, m4 = 3)
}

# Fast MA(1) and AR(1)+noise generators (n x T matrices)
gen_ma1 <- function(n, T_len, theta, re) {
  E <- matrix(re(n * (T_len + 1L)), nrow = n, ncol = T_len + 1L)
  E[, 2L:(T_len + 1L), drop = FALSE] + theta * E[, 1L:T_len, drop = FALSE]
}

gen_ar1_me <- function(n, T_len, alpha, sd_me, re) {
  Y <- dataGen(n, T_len, alpha, re, return_matrix = TRUE)$Y
  Y + matrix(stats::rnorm(n * T_len, 0, sd_me), nrow = n, ncol = T_len)
}

# Fast subsample moment estimator (20 pairings) for Table 1
est_sub_moments_fast <- function(Y_mat, R_rep = 20L) {
  n <- nrow(Y_mat); T_len <- ncol(Y_mat); T2 <- T_len * T_len; M <- floor(n / 2L)
  O_acc <- matrix(0, T_len, T_len); M4_acc <- matrix(0, T2, T2)
  idx_t <- rep(seq_len(T_len), times = T_len); idx_s <- rep(seq_len(T_len), each = T_len)
  for (r in seq_len(R_rep)) {
    perm <- sample.int(n, 2L * M, replace = FALSE)
    D <- Y_mat[perm[seq_len(M)], , drop = FALSE] - Y_mat[perm[(M + 1L):(2L * M)], , drop = FALSE]
    O_acc <- O_acc + crossprod(D) / (2 * M)
    DD <- D[, idx_t, drop = FALSE] * D[, idx_s, drop = FALSE]
    M4_acc <- M4_acc + crossprod(DD) / (2 * M)
  }
  O_hat <- O_acc / R_rep; M4_bar <- M4_acc / R_rep
  swap_idx <- as.vector(matrix(seq_len(T2), T_len, T_len, byrow = TRUE))
  OO <- kronecker(O_hat, O_hat)
  G_mat <- tcrossprod(as.vector(O_hat)) + OO + OO[swap_idx, , drop = FALSE]
  list(Omega = O_hat, Mu4 = array(M4_bar - G_mat, dim = rep(T_len, 4L)))
}

Z_CRIT <- stats::qnorm(0.95) # 1.6448536 (one-sided 5% upper tail)
NUM_CORES <- max(1L, min(16L, detectCores() - 1L))
NSIM <- 1000L

t_start_all <- proc.time()
cat(sprintf("Running full MC suite (NSIM=%d on %d cores)...\n\n", NSIM, NUM_CORES))

# ==============================================================================
# EXPERIMENT 1 (Table 1): Moment Recovery (QML vs Hansen; Fixed Analytical vs Subsample)
# ==============================================================================
cat("--- EXP 1: Moment Recovery (T=3, n=250,1000) ---\n")
t0 <- proc.time()
d1 <- expand.grid(n = c(250L, 1000L), dist = c("rt", "re2"), edf = c(8, 25),
                  a = c(-0.1, 0.5, 0.8), stringsAsFactors = FALSE)
d1$edf[d1$dist != "rt"] <- NA_real_
d1 <- unique(d1); rownames(d1) <- NULL

tab1 <- do.call(rbind, lapply(seq_len(nrow(d1)), function(idx) {
  row <- d1[idx, ]
  re <- make_re(row$dist, row$edf); moms <- exact_moms(row$dist, row$edf)
  T_len <- 3L; PZ <- matrix(1 / T_len, T_len, T_len); M_Z <- diag(T_len) - PZ
  O_tr <- moms["s2"] * VarCov(T_len, row$a)
  M4_tr <- FourthTensor(T_len, moms["s2"], moms["m4"], row$a)
  snd_mask <- upper.tri(O_tr, diag = TRUE)

  RNGkind("L'Ecuyer-CMRG"); set.seed(1000L + idx)
  out <- mclapply(seq_len(NSIM), function(r) {
    Y <- dataGen(row$n, T_len, row$a, re, return_matrix = TRUE)$Y
    a_h <- a.est.hansen(Y, M_Z = M_Z)
    a_q <- a.est.qml(Y)
    E_dd <- Y - rowMeans(Y)
    ar_r <- E_dd[, 2L:T_len] - a_q * E_dd[, 1L:(T_len - 1L)]
    om <- OmegaCalcBlock(PZ, a_q)
    s2_q <- max(mean(ar_r^2) / om["omega1"], 1e-6)
    m4_q <- max((mean(ar_r^4) - om["omega2"] * s2_q^2) / om["omega3"], 1.01 * s2_q^2)
    O_q <- s2_q * VarCov(T_len, a_q)
    M4_q <- FourthTensor(T_len, s2_q, m4_q, a_q)
    sub <- est_sub_moments_fast(Y, R_rep = 20L)
    c(ah = a_h - row$a, aq = a_q - row$a,
      oq_b = sum(O_q[snd_mask] - O_tr[snd_mask]),
      os_b = sum(sub$Omega[snd_mask] - O_tr[snd_mask]),
      oq_e = sqrt(mean((O_q[snd_mask] - O_tr[snd_mask])^2)),
      os_e = sqrt(mean((sub$Omega[snd_mask] - O_tr[snd_mask])^2)),
      f4q_b = mean(M4_q - M4_tr), f4s_b = mean(sub$Mu4 - M4_tr))
  }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
  M <- do.call(rbind, out)
  data.frame(
    n = row$n, dist = row$dist, edf = row$edf, a = row$a,
    han_bias = mean(M[, "ah"]), han_sd = sd(M[, "ah"]),
    qml_bias = mean(M[, "aq"]), qml_sd = sd(M[, "aq"]),
    snd_an_bias = mean(M[, "oq_b"]), snd_an_rmse = mean(M[, "oq_e"]),
    snd_sub_bias = mean(M[, "os_b"]), snd_sub_rmse = mean(M[, "os_e"]),
    f4_an_bias = mean(M[, "f4q_b"]), f4_sub_bias = mean(M[, "f4s_b"]),
    stringsAsFactors = FALSE
  )
}))
print(tab1, digits = 3, row.names = FALSE)
cat(sprintf("Exp 1 runtime: %.1fs\n\n", (proc.time() - t0)["elapsed"]))

# ==============================================================================
# EXPERIMENT 2 (Table 2): Head-to-Head Size in Additive FE with Covariate
# y_{it} = x_{it}*beta + gamma_i + eps_{it}, H0: gamma_1 = ... = gamma_n (q = n-1)
# ==============================================================================
cat("--- EXP 2: Additive FE Size Comparison (n=250,1000; T=3,5) ---\n")
t0 <- proc.time()
d2 <- expand.grid(n = c(250L, 1000L), T_len = c(3L, 5L), dist = c("rt", "re2"),
                  a = c(0, -0.1, 0.5, 0.8), stringsAsFactors = FALSE)
d2$edf <- ifelse(d2$dist == "rt", 8, NA_real_)

tab2 <- do.call(rbind, lapply(seq_len(nrow(d2)), function(idx) {
  row <- d2[idx, ]
  re <- make_re(row$dist, row$edf)
  RNGkind("L'Ecuyer-CMRG"); set.seed(2000L + idx)
  out <- mclapply(seq_len(NSIM), function(r) {
    X <- dataGen(row$n, row$T_len, 0.7, stats::rnorm, return_matrix = TRUE)$Y
    E <- dataGen(row$n, row$T_len, row$a, re, return_matrix = TRUE)$Y
    Y <- 1.0 * X + E
    cp <- competitors_fe(Y, X)
    fg <- fgls_fe_test(Y, X, p = 1L)
    sb <- ols_wald_subsampling_fe(Y, X)
    c(classF = unname(cp["rej_classF"]), cal11 = unname(cp["rej_cal11"]),
      AS23 = unname(cp["rej_AS23"]),
      naive = as.numeric(fg$z_naive > Z_CRIT),
      feas  = as.numeric(fg$z_feas  > Z_CRIT),
      sub   = as.numeric(sb$z       > Z_CRIT))
  }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
  M <- do.call(rbind, out)
  data.frame(n = row$n, T = row$T_len, dist = row$dist, a = row$a,
             t(colMeans(M)), stringsAsFactors = FALSE)
}))
print(tab2, digits = 3, row.names = FALSE)
cat(sprintf("Exp 2 runtime: %.1fs\n\n", (proc.time() - t0)["elapsed"]))

# ==============================================================================
# EXPERIMENT 3 (Table 3): Heterogeneous Slopes / CRC Model vs Large-T Tests
# y_{it} = gamma_{0i} + gamma_{1i}*z_{it} + eps_{it}, H0: gamma_{1i} = bar{gamma}_1
# Persistent bounded-innovation regressor z_{it} (rho_z = 0.7, u ~ Unif[-sqrt(3), sqrt(3)])
# ==============================================================================
cat("--- EXP 3: Heterogeneous Slopes Size Comparison (n=500; T=5,8,12) ---\n")
t0 <- proc.time()
d3 <- expand.grid(T_len = c(5L, 8L, 12L), dist = c("rt", "re2"),
                  a = c(0, 0.5, 0.8), stringsAsFactors = FALSE)
d3$edf <- ifelse(d3$dist == "rt", 8, NA_real_)

tab3 <- do.call(rbind, lapply(seq_len(nrow(d3)), function(idx) {
  row <- d3[idx, ]
  re <- make_re(row$dist, row$edf)
  n_s <- 500L
  RNGkind("L'Ecuyer-CMRG"); set.seed(3000L + idx)
  out <- mclapply(seq_len(NSIM), function(r) {
    Z <- dataGen(n_s, row$T_len, 0.7, re_u, return_matrix = TRUE)$Y
    E <- dataGen(n_s, row$T_len, row$a, re, return_matrix = TRUE)$Y
    Y <- E # H0: gamma_{0i} = 0, gamma_{1i} = 0 (all tests invariant to common slope; AS23 exact)
    cp <- competitors_slopes(Y, Z)
    fg <- fgls_slopes_test(Y, Z)
    c(classF = unname(cp["rej_classF"]), cal11 = unname(cp["rej_cal11"]),
      AS23 = unname(cp["rej_AS23"]), PY08 = unname(cp["rej_PY08"]),
      BW13 = unname(cp["rej_BW13"]),
      naive = as.numeric(fg$z_naive > Z_CRIT),
      feas  = as.numeric(fg$z_feas  > Z_CRIT))
  }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
  M <- do.call(rbind, out)
  data.frame(n = n_s, T = row$T_len, dist = row$dist, a = row$a,
             t(colMeans(M)), stringsAsFactors = FALSE)
}))
print(tab3, digits = 3, row.names = FALSE)
cat(sprintf("Exp 3 runtime: %.1fs\n\n", (proc.time() - t0)["elapsed"]))

# ==============================================================================
# EXPERIMENT 4 (Table 4): Robustness & Boundary of Validity
# Panel A: Error-process specification (AR(2), MA(1), AR(1)+ME) in Additive FE (n=500, T=5, t8)
# Panel B: Cross-unit heteroskedasticity stress test in Slopes (n=500, T=5, t8)
# ==============================================================================
cat("--- EXP 4: Robustness (AR(2), Misspecification, Heteroskedasticity) ---\n")
t0 <- proc.time()
n_r <- 500L; T_r <- 5L

run_panelA <- function(label, gen_fn, seed_id, do_ar2 = FALSE) {
  RNGkind("L'Ecuyer-CMRG"); set.seed(seed_id)
  out <- mclapply(seq_len(NSIM), function(r) {
    X <- dataGen(n_r, T_r, 0.7, stats::rnorm, return_matrix = TRUE)$Y
    E <- gen_fn()
    Y <- X + E
    cp <- competitors_fe(Y, X)
    fg1 <- fgls_fe_test(Y, X, p = 1L)
    fg2 <- if (do_ar2) fgls_fe_test(Y, X, p = 2L) else list(z_feas = NA_real_)
    sb <- ols_wald_subsampling_fe(Y, X)
    c(classF = unname(cp["rej_classF"]), AS23 = unname(cp["rej_AS23"]),
      FGLS_AR1 = as.numeric(fg1$z_feas > Z_CRIT),
      FGLS_AR2 = if (do_ar2) as.numeric(fg2$z_feas > Z_CRIT) else NA_real_,
      Sub_OLS  = as.numeric(sb$z > Z_CRIT))
  }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
  M <- do.call(rbind, out)
  data.frame(DGP = label, t(colMeans(M)), stringsAsFactors = FALSE)
}

tab4A <- rbind(
  run_panelA("AR(2): (0.6, -0.25)", function() dataGen(n_r, T_r, c(0.6, -0.25), re_t8, return_matrix = TRUE)$Y, 4101L, do_ar2 = TRUE),
  run_panelA("MA(1): theta=0.5",    function() gen_ma1(n_r, T_r, 0.5, re_t8), 4102L, do_ar2 = TRUE),
  run_panelA("AR(1)+ME: a=0.7, sd=0.7", function() gen_ar1_me(n_r, T_r, 0.7, 0.7, re_t8), 4103L, do_ar2 = TRUE)
)
cat("Panel A (Error Specification, Additive FE, n=500, T=5, t8):\n")
print(tab4A, digits = 3, row.names = FALSE)

# Panel B: Cross-unit heteroskedasticity sigma_i = exp(d1 * u_i + d2 * zbar_i)
d4B <- data.frame(
  Case = c("Indep. scale (d1=0.6, d2=0)", "Indep. scale (d1=0.6, d2=0)",
           "Cov.-dep. mild (d1=0, d2=0.3)", "Cov.-dep. mild (d1=0, d2=0.3)",
           "Cov.-dep. strong (d1=0, d2=0.6)", "Cov.-dep. strong (d1=0, d2=0.6)"),
  d1 = c(0.6, 0.6, 0, 0, 0, 0),
  d2 = c(0, 0, 0.3, 0.3, 0.6, 0.6),
  a  = c(0, 0.5, 0, 0.5, 0, 0.5),
  stringsAsFactors = FALSE
)

tab4B <- do.call(rbind, lapply(seq_len(nrow(d4B)), function(idx) {
  row <- d4B[idx, ]
  RNGkind("L'Ecuyer-CMRG"); set.seed(4200L + idx)
  out <- mclapply(seq_len(NSIM), function(r) {
    Z <- dataGen(n_r, T_r, 0.7, re_u, return_matrix = TRUE)$Y
    E <- dataGen(n_r, T_r, row$a, re_t8, return_matrix = TRUE)$Y
    u_i <- stats::rnorm(n_r)
    sig_i <- exp(row$d1 * u_i + row$d2 * rowMeans(Z))
    Y <- E * sig_i
    cp <- competitors_slopes(Y, Z)
    fg <- fgls_slopes_test(Y, Z)
    c(classF = unname(cp["rej_classF"]), cal11 = unname(cp["rej_cal11"]),
      AS23 = unname(cp["rej_AS23"]), PY08 = unname(cp["rej_PY08"]),
      FGLS_Thm42 = as.numeric(fg$z_feas > Z_CRIT))
  }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
  M <- do.call(rbind, out)
  data.frame(Case = row$Case, a = row$a, t(colMeans(M)), stringsAsFactors = FALSE)
}))
cat("\nPanel B (Heteroskedasticity Stress Test, Slopes, n=500, T=5, t8):\n")
print(tab4B, digits = 3, row.names = FALSE)
cat(sprintf("Exp 4 runtime: %.1fs\n\n", (proc.time() - t0)["elapsed"]))

# ==============================================================================
# EXPERIMENT 5 (Table 5 & Figures 1-2): Local Power Curves (n^{-1/4} rate)
# n = 500, T = 5, t8 innovations, alpha in {0, 0.5, 0.8}, c in {0, 0.5, 1.0, 1.5, 2.0, 2.5}
# Panel A: Known-Group FE (G = 250 groups of 2 units) -> FGLS vs Subsampling OLS vs Infeasible
# Panel B: Heterogeneous Slopes -> FGLS vs Infeasible vs PY2008 (size-adjusted)
# Both Dense (gamma ~ N(0, c^2/sqrt(n))) and Sparse (10% nonzero, same total L2 signal!)
# ==============================================================================
cat("--- EXP 5: Local Power Curves (n=500, T=5, t8) ---\n")
t0 <- proc.time()
n_p <- 500L; T_p <- 5L; G_p <- 250L
c_grid <- c(0, 0.5, 1.0, 1.5, 2.0, 2.5)
a_grid <- c(0, 0.5, 0.8)
moms_t8 <- exact_moms("rt", 8)

# Panel A: Known-Group FE power
power_fe <- do.call(rbind, lapply(a_grid, function(a_val) {
  do.call(rbind, lapply(c("Dense", "Sparse"), function(alt_type) {
    # Run c = 0 first to get empirical 95% critical values for size-adjusted power too
    sim_for_c <- function(c_val, seed_id) {
      RNGkind("L'Ecuyer-CMRG"); set.seed(seed_id)
      out <- mclapply(seq_len(NSIM), function(r) {
        E <- dataGen(n_p, T_p, a_val, re_t8, return_matrix = TRUE)$Y
        if (c_val == 0) {
          Y <- E
        } else if (alt_type == "Dense") {
          g <- stats::rnorm(G_p, 0, c_val / (n_p^0.25))
          Y <- E + rep(g, each = 2L)
        } else {
          # Sparse 10% nonzero with identical expected L2 norm: Var = c^2 / sqrt(n)
          k_sp <- as.integer(round(0.10 * G_p))
          g <- rep(0, G_p)
          g[seq_len(k_sp)] <- stats::rnorm(k_sp, 0, (c_val / sqrt(0.10)) / (n_p^0.25))
          Y <- E + rep(g, each = 2L)
        }
        grouped_fe_tests(Y, alpha_true = a_val, sig2_true = moms_t8["s2"], mu4_true = moms_t8["m4"])
      }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
      do.call(rbind, out)
    }
    M0 <- sim_for_c(0, 5100L + round(10 * a_val) + (if (alt_type == "Sparse") 100L else 0L))
    crit_sub  <- stats::quantile(M0[, "z_sub"],    0.95, names = FALSE)
    crit_feas <- stats::quantile(M0[, "z_feas"],   0.95, names = FALSE)
    crit_inf  <- stats::quantile(M0[, "z_infeas"], 0.95, names = FALSE)

    do.call(rbind, lapply(seq_along(c_grid), function(ci) {
      cv <- c_grid[ci]
      M <- if (cv == 0) M0 else sim_for_c(cv, 5200L + 100L * ci + round(10 * a_val) + (if (alt_type == "Sparse") 1000L else 0L))
      data.frame(
        a = a_val, Alt = alt_type, c = cv,
        raw_inf  = mean(M[, "z_infeas"] > Z_CRIT),
        raw_feas = mean(M[, "z_feas"]   > Z_CRIT),
        raw_sub  = mean(M[, "z_sub"]    > Z_CRIT),
        sa_inf   = mean(M[, "z_infeas"] > crit_inf),
        sa_feas  = mean(M[, "z_feas"]   > crit_feas),
        sa_sub   = mean(M[, "z_sub"]    > crit_sub),
        stringsAsFactors = FALSE
      )
    }))
  }))
}))
cat("Panel A (Grouped FE Power):\n")
print(power_fe[power_fe$Alt == "Dense", ], digits = 3, row.names = FALSE)

# Panel B: Heterogeneous Slopes power (Dense & Sparse)
power_slopes <- do.call(rbind, lapply(a_grid, function(a_val) {
  do.call(rbind, lapply(c("Dense", "Sparse"), function(alt_type) {
    sim_for_c <- function(c_val, seed_id) {
      RNGkind("L'Ecuyer-CMRG"); set.seed(seed_id)
      out <- mclapply(seq_len(NSIM), function(r) {
        Z <- dataGen(n_p, T_p, 0.7, re_u, return_matrix = TRUE)$Y
        E <- dataGen(n_p, T_p, a_val, re_t8, return_matrix = TRUE)$Y
        if (c_val == 0) {
          Y <- E
        } else if (alt_type == "Dense") {
          g1 <- stats::rnorm(n_p, 0, c_val / (n_p^0.25))
          Y <- Z * g1 + E
        } else {
          k_sp <- as.integer(round(0.10 * n_p))
          g1 <- rep(0, n_p)
          g1[seq_len(k_sp)] <- stats::rnorm(k_sp, 0, (c_val / sqrt(0.10)) / (n_p^0.25))
          Y <- Z * g1 + E
        }
        fg_f <- fgls_slopes_test(Y, Z)
        fg_i <- fgls_slopes_test(Y, Z, alpha_override = a_val, sig2_override = moms_t8["s2"], mu4_override = moms_t8["m4"])
        cp <- competitors_slopes(Y, Z)
        c(z_infeas = fg_i$z_naive, z_feas = fg_f$z_feas,
          z_PY08 = unname(cp["z_PY08"]), z_AS23 = unname(cp["z_AS23"]))
      }, mc.cores = NUM_CORES, mc.set.seed = TRUE)
      do.call(rbind, out)
    }
    M0 <- sim_for_c(0, 6100L + round(10 * a_val) + (if (alt_type == "Sparse") 100L else 0L))
    crit_inf  <- stats::quantile(M0[, "z_infeas"], 0.95, names = FALSE)
    crit_feas <- stats::quantile(M0[, "z_feas"],   0.95, names = FALSE)
    crit_py   <- stats::quantile(M0[, "z_PY08"],   0.95, names = FALSE)
    crit_as   <- stats::quantile(M0[, "z_AS23"],   0.95, names = FALSE)

    do.call(rbind, lapply(seq_along(c_grid), function(ci) {
      cv <- c_grid[ci]
      M <- if (cv == 0) M0 else sim_for_c(cv, 6200L + 100L * ci + round(10 * a_val) + (if (alt_type == "Sparse") 1000L else 0L))
      data.frame(
        a = a_val, Alt = alt_type, c = cv,
        raw_inf  = mean(M[, "z_infeas"] > Z_CRIT),
        raw_feas = mean(M[, "z_feas"]   > Z_CRIT),
        sa_inf   = mean(M[, "z_infeas"] > crit_inf),
        sa_feas  = mean(M[, "z_feas"]   > crit_feas),
        sa_PY08  = mean(M[, "z_PY08"]   > crit_py),
        sa_AS23  = mean(M[, "z_AS23"]   > crit_as),
        stringsAsFactors = FALSE
      )
    }))
  }))
}))
cat("\nPanel B (Heterogeneous Slopes Power, Dense):\n")
print(power_slopes[power_slopes$Alt == "Dense", ], digits = 3, row.names = FALSE)
cat(sprintf("Exp 5 runtime: %.1fs\n\n", (proc.time() - t0)["elapsed"]))

# Save all results
all_res <- list(tab1 = tab1, tab2 = tab2, tab3 = tab3, tab4A = tab4A, tab4B = tab4B,
                power_fe = power_fe, power_slopes = power_slopes)
saveRDS(all_res, file = "mc_paper_results.rds")

# ==============================================================================
# Generate Publication-Quality Power Curve Figures (PDF + PNG)
# ==============================================================================
plot_power_fe <- function(file_path, is_pdf = FALSE) {
  if (is_pdf) grDevices::pdf(file_path, width = 9.5, height = 3.9) else grDevices::png(file_path, width = 1425, height = 585, res = 150)
  on.exit(grDevices::dev.off())
  graphics::par(mfrow = c(1, 3), mar = c(4.1, 4.0, 2.5, 0.9), oma = c(2.4, 0, 1.8, 0))
  cols <- c("#1b4f72", "#c0392b", "#2e7d32")
  for (a_val in a_grid) {
    sub_d <- power_fe[power_fe$a == a_val & power_fe$Alt == "Dense", ]
    sub_s <- power_fe[power_fe$a == a_val & power_fe$Alt == "Sparse", ]
    graphics::plot(sub_d$c, sub_d$sa_feas, type = "b", pch = 16, lwd = 2.2, col = cols[1],
                   ylim = c(0, 1), xlab = expression(paste("Local alternative scale ", c)),
                   ylab = if (a_val == 0) "Size-adjusted power (5%)" else "",
                   main = bquote(alpha == .(a_val)))
    graphics::grid(col = "gray88"); graphics::abline(h = 0.05, lty = 3, col = "gray50")
    graphics::lines(sub_d$c, sub_d$sa_inf,  type = "b", pch = 1,  lwd = 1.6, lty = 2, col = "gray35")
    graphics::lines(sub_d$c, sub_d$sa_sub,  type = "b", pch = 17, lwd = 2.2, col = cols[2])
    graphics::lines(sub_s$c, sub_s$sa_feas, type = "b", pch = 15, lwd = 1.6, lty = 3, col = cols[3])
  }
  graphics::mtext(expression(bold(paste("Local Power Curves: Known-Group Fixed Effects (", n == 500, ", ", G == 250, ", ", T == 5, ", ", t[8], ")"))),
                  outer = TRUE, cex = 1.02, line = 0.3)
  graphics::par(fig = c(0, 1, 0, 1), oma = c(0, 0, 0, 0), mar = c(0, 0, 0, 0), new = TRUE)
  graphics::plot(0, 0, type = "n", bty = "n", xaxt = "n", yaxt = "n")
  graphics::legend("bottom", horiz = TRUE, bty = "n", cex = 0.82,
                   legend = c("FGLS F (Dense)", "Infeasible GLS F", "Subsample OLS (Dense)", "FGLS F (Sparse 10%)"),
                   col = c(cols[1], "gray35", cols[2], cols[3]),
                   lty = c(1, 2, 1, 3), pch = c(16, 1, 17, 15), lwd = c(2.2, 1.6, 2.2, 1.6))
}

plot_power_slopes <- function(file_path, is_pdf = FALSE) {
  if (is_pdf) grDevices::pdf(file_path, width = 9.5, height = 3.9) else grDevices::png(file_path, width = 1425, height = 585, res = 150)
  on.exit(grDevices::dev.off())
  graphics::par(mfrow = c(1, 3), mar = c(4.1, 4.0, 2.5, 0.9), oma = c(2.4, 0, 1.8, 0))
  cols <- c("#1b4f72", "#c0392b", "#2e7d32")
  for (a_val in a_grid) {
    sub_d <- power_slopes[power_slopes$a == a_val & power_slopes$Alt == "Dense", ]
    sub_s <- power_slopes[power_slopes$a == a_val & power_slopes$Alt == "Sparse", ]
    graphics::plot(sub_d$c, sub_d$sa_feas, type = "b", pch = 16, lwd = 2.2, col = cols[1],
                   ylim = c(0, 1), xlab = expression(paste("Local alternative scale ", c)),
                   ylab = if (a_val == 0) "Size-adjusted power (5%)" else "",
                   main = bquote(alpha == .(a_val)))
    graphics::grid(col = "gray88"); graphics::abline(h = 0.05, lty = 3, col = "gray50")
    graphics::lines(sub_d$c, sub_d$sa_inf,  type = "b", pch = 1,  lwd = 1.6, lty = 2, col = "gray35")
    graphics::lines(sub_d$c, sub_d$sa_PY08, type = "b", pch = 17, lwd = 2.0, col = cols[2])
    graphics::lines(sub_s$c, sub_s$sa_feas, type = "b", pch = 15, lwd = 1.6, lty = 3, col = cols[3])
  }
  graphics::mtext(expression(bold(paste("Local Power Curves: Heterogeneous Slopes / CRC Model (", n == 500, ", ", T == 5, ", ", t[8], ")"))),
                  outer = TRUE, cex = 1.02, line = 0.3)
  graphics::par(fig = c(0, 1, 0, 1), oma = c(0, 0, 0, 0), mar = c(0, 0, 0, 0), new = TRUE)
  graphics::plot(0, 0, type = "n", bty = "n", xaxt = "n", yaxt = "n")
  graphics::legend("bottom", horiz = TRUE, bty = "n", cex = 0.82,
                   legend = c("FGLS F (Dense)", "Infeasible GLS F", "PY08 (Size-Adj.)", "FGLS F (Sparse 10%)"),
                   col = c(cols[1], "gray35", cols[2], cols[3]),
                   lty = c(1, 2, 1, 3), pch = c(16, 1, 17, 15), lwd = c(2.2, 1.6, 2.0, 1.6))
}

plot_power_fe("fig_power_fe.pdf", TRUE)
plot_power_fe("fig_power_fe.png", FALSE)
plot_power_slopes("fig_power_slopes.pdf", TRUE)
plot_power_slopes("fig_power_slopes.png", FALSE)

cat(sprintf("TOTAL SUITE RUNTIME: %.1fs\n", (proc.time() - t_start_all)["elapsed"]))
