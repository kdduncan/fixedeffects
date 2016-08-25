set.seed(1989)
nsim <- 20

#### test notes ###
# running the mcdesign with nsim = 50 and n = 100 did not throw any errors (x3)
# running with n = 100,200, threw errors for n = 200, nrst = n*k-1 (x2): still says "50 or more warnings"
# 50: In sqrt((2 + 2 * scaleTerm + kEst * DAvg)/nrst) : NaNs produced
# on a third attempt a few showed up at the n*k/2 level

require(lmtest)
require(sandwich)
require(geoR)

# want to employ the model

mcdesign <- expand.grid(n = c(100,200,600), # number of observations
                        T = c(5,10,20),
                        x = c("norm","cauchy"), # what distribution to pull regressors from
                        e = c("rt", "re2"), # error term structure
                        edf = c(5, 30), #  effective degrees of freedom if using the students t-test
                         stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

rpval <- function(n,T,rx, px, re) {

  sub1 <- seq(1,n*T,by = T)
  sub2 <- seq(1,n*3, by = 3)
  # now matches Orme and Yamagata 2014
  x <- c() # shared coefficients
  z <- matrix(0,n*T,n*3) # stacked fixed effect regressors
  for (i in 1:n){
    xt <- cbind(matrix(1,T,1),matrix(runif(n,1,31),T,1))
    z3t <- c(5+runif(1,-0.5,.5))
    for (t in 2:T){
      z3t <- rbind(z3t,0.1*t+0.5*z3t[t-1]+runif(1,-0.5,0.5))
    }
    xt <- cbind(xt,z3t)
    x <- rbind(x,xt)
    z[sub1[i]:(sub1[i]+T-1),sub2[i]:(sub2[i]+2)] <- xt
  }
  

  # how do I want to fit in my extra regressors?
  
  # homoskedasticity
  y1 <- x[,1]+x[,2]*2+x[,3]*3+re(n)
  
  # cross-sectional one-break-in-volatitility Heteroskedastcitiy
  sig1 <- 0.5
  sig2 <- 1.5
  b <- ceiling(n/2)
  u <- c(sig1*re2(T*b),sig2*re(T*(n-b)))
  
  y2 <- x[,1]+x[,2]*2+x[,3]*3+u
  
  # time series one-break-in-volatility heteroskedasticity
  sig1 <- 0.5
  sig2 <- 1.5
  b <- ceiling(T/2)
  u <- rep(c(sig1*re(b),sig2*re(T-b)),n)
  
  y3 <- x[,1]+x[,2]*2+x[,3]*3+re(n*T)
  
  # conditional heteroskedasticity depending on a regressor
  sig <- rinvchisq(n*T,1,scale = (x[,2]-1)/30)
  
  y4 <- x[,1]+x[,2]*2+x[,3]*3+sig*+re(n)
  
  # time series conditional heteroskedasticity
  u <- c()
  for (i in 1:n){
    t2 <- c(-49:T)
    ut <- c(0)
    sig2 <- c(0.5)
    for(t in 2:length(t2)){
      sig2 <- rbind(sig2,0.5+0.25*ut[t-1]+0.25*sig2[t-1])
      ut <- rbind(ut,sig2[t]*re(1))
    }
    ut <- ut[51:length(t2)]
    u <- c(u,ut)
  }

  
  y5 <- x[,1]+x[,2]*2+x[,3]*3+u
  
  
  # calculates the f and normal approximation for now
  stats1 <- AllStats(y1, X.null = x, X.alt = z)
  stats2 <- AllStats(y2, X.null = x, X.alt = z)
  stats3 <- AllStats(y3, X.null = x, X.alt = z)
  stats4 <- AllStats(y4, X.null = x, X.alt = z)
  stats5 <- AllStats(y5, X.null = x, X.alt = z)
  
  
  c("F1"    = pf(stats1[1], (n-1)*3 ,n*(T-3), lower.tail = FALSE),
    "F2"    = pf(stats2[1], (n-1)*3 ,n*(T-3),lower.tail = FALSE),
    "F3"    = pf(stats3[1], (n-1)*3 ,n*(T-3),lower.tail = FALSE),
    "F4"    = pf(stats4[1], (n-1)*3 ,n*(T-3),lower.tail = FALSE),
    "F5"    = pf(stats5[1], (n-1)*3 ,n*(T-3),lower.tail = FALSE),
    "N1"    = pnorm(stats1[2], lower.tail = FALSE),
    "N2"    = pnorm(stats2[2], lower.tail = FALSE),
    "N3"    = pnorm(stats3[2], lower.tail = FALSE),
    "N4"    = pnorm(stats4[2], lower.tail = FALSE),
    "N5"    = pnorm(stats5[2], lower.tail = FALSE))
}           


### MONTE-CARLO ###

domc <- function(mcdesign, nsim, het = FALSE, size = 0.05) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      rx <- eval(parse(text = paste("r", x, sep = ""))) # rnorm or rcauchy gives draws from the distribution
      px <- eval(parse(text = paste("p", x, sep = ""))) # pnorm gives distribution function
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      rpval(n,T, rx, px, re)
    })) < size)
    data.frame(mcdesign[i,], stat = names(simavg), r.prob = simavg, row.names = seq_along(simavg))
  }))}

### GENERAL FUNCTIONS ###

re2 <- function(n) rexp(n) - 1 # centered exponential distribution

AllStats <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    n <- length(Y)
    k <- dim(X.alt)[2]
    nrst <- k - dim(X.null)[2]
    sdest <- sdf(Y, X.null, X.alt, P.null, P.alt)
    
    ## Finally, calculate and return the different tests.
    fvalue <- fstat(Y, X.null, X.alt, P.null, P.alt)
    nvalue <- (fvalue - 1) / sdest
    
    c(fvalue, nvalue)
  }

fstat <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    dim(Y) <- NULL
    X.null <- as.matrix(X.null)
    X.alt <- as.matrix(X.alt)
    
    nobs <- length(Y)
    nreg <- ncol(X.alt)
    nrst <- nreg - ncol(X.null)
    
    e.null <- Y - crossprod(P.null, Y)
    e.alt  <- Y - crossprod(P.alt,  Y)
    
    drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg)))
  }

cterm.proposed <- function(n, k, nrst)
  nrst / (n - k)
cterm <-function(n, k, nrst)
  (n - k)^2 / (n - k - 2)^2 * (nrst + n - k - 2) / (n - k - 4) - 1

# throwing errors!
sdf <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt), useProposed = FALSE) {
    dim(Y) <- NULL
    X.null <- as.matrix(X.null)
    X.alt <- as.matrix(X.alt)
    
    nreg <- ncol(X.alt)
    nrst <- nreg - ncol(X.null)
    
    nobs <- length(Y)
    
    scaleTerm <- if(useProposed) {
      cterm.proposed(nobs, nreg, nrst)
    } else {
      cterm(nobs, nreg, nrst)
    }
    DAvg <- drop(crossprod((1 + scaleTerm) * diag(P.alt) - diag(P.null) - scaleTerm) / nrst)
    kEst <- max(ekurtosis(Y, X.null, P.null), 0)
    tryCatch(sqrt((2 + 2*scaleTerm + kEst*DAvg) / nrst)) #  In sqrt((2 + 2 * scaleTerm + kEst * DAvg)/nrst) : NaNs produced??
  }

sdf.pop <-
  function(Y, X.null, X.alt, useProposed = FALSE) {
    dim(Y) <- NULL
    X.null <- as.matrix(X.null)
    X.alt <- as.matrix(X.alt)
    
    nobs <- length(Y)
    nreg <- ncol(X.alt)
    nrst <- nreg - ncol(X.null)
    
    if (useProposed) {
      sqrt(2 * (1 + cterm.proposed(nobs, nreg, nrst)) / nrst)
    } else {
      sqrt(2 * (1 + cterm(nobs, nreg, nrst)) / nrst)
    }
  }

P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

nstat <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    dim(Y) <- NULL
    X.null <- as.matrix(X.null)
    X.alt <- as.matrix(X.alt)
    
    nobs <- length(Y)
    nreg <- ncol(X.alt)
    nrst <- nreg - ncol(X.null)
    
    (fstat(Y, X.null, X.alt, P.null, P.alt) - 1) /
      max(sdf.pop(Y, X.null, X.alt), sdf(Y, X.null, X.alt, P.null, P.alt))
  }


ekurtosis <- function(Y, X, P.X = P(X)) {
  nobs <- nrow(X)
  nreg <- ncol(X)
  e <- Y - crossprod(P.X, Y)
  s2 <- drop(crossprod(e) / (nobs-nreg))
  
  wSigma  <- 6*nreg/nobs + mean(- 15*diag(P.X)^2 + 12*diag(P.X)^3 - 3*rowSums(P.X^4))
  wMuFour <- 1 - 4*nreg/nobs + mean(6*diag(P.X)^2 - 4*diag(P.X)^3 + rowSums(P.X^4))
  
  mean(e^4/s2^2)/wMuFour - wSigma/wMuFour - 3
}

## homoskedastic monte carlo
mc.hom <- domc(mcdesign, nsim, FALSE)

mc.hom.N <- mc.hom[mc.hom$stat == "N",]
mc.hom.f <- mc.hom[mc.hom$stat == "F",]
mc.hom.Wald <- mc.hom[mc.hom$stat == "Wald",]

## heteroskedastic monte carlo
# mc.het <- domc(mcdesign, nsim, TRUE)

save(mc.hom, file = "makesizetable.Rdata")