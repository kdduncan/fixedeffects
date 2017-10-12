# power tests for the regular F-test

set.seed(209)
nsim <- 1
require(lmtest)
require(sandwich)


re2 <- function(n) rexp(n) - 1 # centered exponential distribution

AllStats <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    n <- length(Y)
    k <- dim(X.alt)[2]
    nrst <- k - dim(X.null)[2]
    ## We're going to use the estimate of the F random variable's
    ## standard deviation to scale the G-hat statistic to have variance
    ## equal to the population variance of the F random variable.  Since
    ## this scale factor is sometimes mis-estimated, we will ignore
    ## optimistic estimates that are smaller than the population
    ## standard deviation under normality.  This way we can be sure that
    ## the size of the new test is at least as good as the size of the
    ## original F-test.

    
    ## Finally, calculate and return the three different tests.
    fvalue <- fstat(Y, X.null, X.alt, P.null, P.alt)
    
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
    
    e.null <- Y - crossprod(P.null, Y)
    e.alt  <- Y - crossprod(P.alt,  Y)
    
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
    sqrt((2 + 2*scaleTerm + kEst*DAvg) / nrst)
  }

sdf.pop <-
  function(Y, X.null, X.alt, useProposed = FALSE) {
    dim(Y) <- NULL
    X.null <- as.matrix(X.null)
    X.alt <- as.matrix(X.alt)
    
    nobs <- length(Y)
    nreg <- ncol(X.alt)
    nrst <- nreg - ncol(X.null)
    . 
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


ekurtosis <- function(Y, X, P.X = P(X)) {
  nobs <- nrow(X)
  nreg <- ncol(X)
  e <- Y - crossprod(P.X, Y)
  s2 <- drop(crossprod(e) / (nobs-nreg))
  
  wSigma  <- 6*nreg/nobs + mean(- 15*diag(P.X)^2 + 12*diag(P.X)^3 - 3*rowSums(P.X^4))
  wMuFour <- 1 - 4*nreg/nobs + mean(6*diag(P.X)^2 - 4*diag(P.X)^3 + rowSums(P.X^4))
  
  mean(e^4/s2^2)/wMuFour - wSigma/wMuFour - 3
}

mcdesign <- expand.grid(n = c(100,200,600),
                        t = c(5,10,20),
                        ar <- c(0.1,0.5),
                        e = c("rt", "re2"),
                        edf = c(5, 30), stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
colnames(mcdesign) <- c("n","t","a","e","edf")
row.names(mcdesign) <- seq_along(mcdesign$n)


rpval <- function(n,t, a, re) {
  x <-  diag(n) %x% rep(1,t)
  x.null <- matrix(1,nrow = n*t, ncol = 1)
  y <- c()
  
  for (i in 1:n){
    yt <- arima.sim(n = t, list(ar = a), rand.gen = function(n, ...) re(n))
    y <- cbind(y,yt)
  }
  y <- as.vector(y)

  stats <- AllStats(y, X.null = x.null, X.alt = x)
  
  k <- dim(x)[2]
  nrst <- k - dim(x.null)[2]
  c("F"    = pf(stats[1], nrst, n*t - n, lower.tail = FALSE))
}


domc <- function(mcdesign, nsim, size = 0.05) {
  # constructs and executes a function call from a name or a function
  # and a list of arguments to be passed to it
  
  # rbind is the function, lapply(...) is the list of arguments
  # lapply returns a list of the same length as X, 
  # each element of which is the result of applying FUN to the corresponding element of X.
  
  # the function is...
  # simavg
  
  # rowMeans evaluates the mean of a row in a matrix
  # rx, px, re,... all just parse out the information from the design matrix
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- mean(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      rpval(n, t,a, re)
    })) < size)
    data.frame(mcdesign[i,], stat = "F-test", r.prob = simavg, row.names = seq_along(simavg))
  }))}


## homoskedastic onte carlo
nsim <- 200
mc <- domc(mcdesign, nsim)
