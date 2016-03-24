set.seed(209)
nsim <- 5000
require(ftestLargeK)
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
    sdest <- sdf(Y, X.null, X.alt, P.null, P.alt)
    GScale1 <- min(1, sdf.pop(Y, X.null, X.alt)/sdf(Y, X.null, X.alt, P.null, P.alt))
    GScale2 <- min(1, sdf.pop(Y, X.null, X.alt, useProposed=TRUE) /
                     sdf(Y, X.null, X.alt, P.null, P.alt, useProposed=TRUE))
    
    ## Finally, calculate and return the three different tests.
    fvalue <- fstat(Y, X.null, X.alt, P.null, P.alt)
    gvalue1 <- GScale1*(fvalue-1) + 1
    gvalue2 <- GScale2*(fvalue-1) + 1
    nvalue <- (fvalue - 1) / sdest
    
    c(fvalue, gvalue1, gvalue2, nvalue)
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


# design matrix
# n is number of observations
# e is...
# edf is effective degrees of freedom
# k is numb of regressors to n
# nrest is...
# mcdesign edf is...
mcdesign <- expand.grid(n = c(100, 200, 500),
                        x = c("norm", "cauchy"),
                        e = c("rt", "re2"),
                        edf = c(5, 30),
                        k = c(.1, .25, .5),
                        nrest = c("1", "k/2", "k-1"), stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

# takes in a bunch of things
rpval <- function(n, rx, px, re, k, nrst, het = FALSE) {
  # makes a matrix with data drawn from either a normal or cauchy distributions with dimenions n x k-1
  x <- cbind(1, matrix(rx(n * (k-1)), n, k-1)) # matrix of n*(k-1) cauchy or normal draws
                                               # defaults to mean/location = 0, sd/scale = 1
  y <- if(het) {
    re(n) * (1 + px(x[,2]))
  } else re(n) # just also draws from either rt or re2?
  # "and ε_t is drawn from Student’s t distribution with 5 or 30 degrees
  # of freedom, or from the Exponential distribution (centered to have mean zero"
  
  # is this wrong? This is defining Y to be either drawn from the student's t dist or exponential
  # rather then letting y = x_t+ e_t...
  
  # or does drawing y from these and subtracting mean zero processes still just give the right errors...
  
  stats <- AllStats(y, X.null = x[,1:(k-nrst), drop = FALSE], X.alt = x)

  d <- data.frame(y, x)
  mfull <- lm(formula(paste("y ~ ", paste(paste("X", 1:3, sep = ""), collapse = " + "), "-1")), d)
  mrest <- lm(formula(paste("y ~ ", paste(paste("X", 1:2, sep = ""), collapse = " + "), "-1")), d)

  wald <- if(het) {
    waldtest(mfull, mrest, vcov = vcovHC, test = "Chisq")[2,4]
  } else {
    pchisq(nrst*stats[1], nrst, lower.tail = FALSE)
  }
  
  c("F"    = pf(stats[1], nrst, n - k, lower.tail = FALSE), 
    "Ghat" = pf(stats[2], nrst, n - k, lower.tail = FALSE),
    "GEasy" = pf(stats[3], nrst, n - k, lower.tail = FALSE),
    "N"    = pnorm(stats[4], lower.tail = FALSE),          
    "Wald" = wald)
}                    

## basic monte carlo

# feed in a design matrix, and number of simulations

domc <- function(mcdesign, nsim, het = FALSE, size = 0.05) {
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
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      rx <- eval(parse(text = paste("r", x, sep = ""))) # rnorm or rcauchy gives draws from the distribution
      px <- eval(parse(text = paste("p", x, sep = ""))) # pnorm gives distribution function
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
       # re is used to define y
      # if is.na(edf) = re or rt2
      # else, is e(
      k <- n * k # number of regressors
      nrst <- eval(parse(text = nrest)) # nrest
      rpval(n, rx, px, re, k, nrst, het) #rpval...
    })) < size)
    data.frame(mcdesign[i,], stat = names(simavg), r.prob = simavg, row.names = seq_along(simavg))
}))}

## homoskedastic monte carlo
mc.hom <- domc(mcdesign, nsim, FALSE)
## heteroskedastic monte carlo
mc.het <- domc(mcdesign, nsim, TRUE)

save(mc.hom, mc.het, file = "mc/makesizetable.Rdata")
