# power tests for the regular F-test

mcdesign <- expand.grid(n = c(100,200,600), # number of observations
                        t = c(5,10,20),
                        a <- c(0.1,0.5),
                        e = c("rt", "re2"),
                        edf = c(5, 30), stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

domc <- function(mcdesign, nsim, size = 0.05) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- colMeans(as.matrix(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      rpval(n,t, a, re)
    })) < size))
    data.frame(mcdesign[i,], stat = "F", r.prob = simavg, row.names = seq_along(simavg))
  }))
}

rpval <- function(n,t, a, re) {
  x <-  diag(n) %x% rep(1,t)
  
  y <- c()
  for (i in 1:n){
    yt <- arima.sim(n = t, list(ar = a), rand.gen = function(n, ...) re(n))
    y <- cbind(y,yt)
  }
  y <- as.vector(y)

  stats <- AllStats(y, X.null = 0, X.alt = x)
  
  c("F"    = pf(stats[1], nrst, n*t - n, lower.tail = FALSE))
}


### GENERAL FUNCTIONS ###

re2 <- function(n) rexp(n) - 1 # centered exponential distribution

AllStats <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    n <- length(Y)
    k <- dim(X.alt)[2]
    nrst <- k - dim(X.null)[2]
    #sdest <- sdf(Y, X.null, X.alt, P.null, P.alt)
    
    ## Finally, calculate and return the different tests.
    fvalue <- fstat(Y, X.null, X.alt, P.null, P.alt)
    #nvalue <- (fvalue - 1) / sdest
    
    c(fvalue)
  }

fstat <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    dim(Y) <- NULL
    X.null <- as.matrix(X.null)
    X.alt <- as.matrix(X.alt)
    
    nobs <- length(Y)
    nreg <- ncol(X.alt)
    nrst <- nreg - ncol(X.null)
    
    e.null <- as.vector(Y - crossprod(P.null, Y))
    e.alt  <- as.vector(Y - crossprod(P.alt,  Y))
    
    drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg)))
  }

cterm.proposed <- function(n, k, nrst)
  nrst / (n - k)
cterm <-function(n, k, nrst)
  (n - k)^2 / (n - k - 2)^2 * (nrst + n - k - 2) / (n - k - 4) - 1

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
nsim <- 1000
mc.hom <- domc(mcdesign, nsim)
