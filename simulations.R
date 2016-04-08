set.seed(1989)
nsim <- 10

require(lmtest)
require(sandwich)

# the point of this is to provide a variety of simulations of the f-test under a variety of cases
# we have panel cases where the DGP is drawn from... normal, cauchy, unbalanced
# different observations lengths, n = 100,200,500
# error terms are drawn from either a students t with either 5 or 30 effective degrees of freedom
#             or centered exponential distribution
# k grows at different rates
# J grows at different rates
# q/nrest equal to 1, k/2, k-1

# we want to test that for two j, k, \sum_{i=1}^{K}B_{j,i}-B_{k,i} = 0

# then compare F-test, Wald test, and the normal approximation test based on Lemma 2.1

# design matrix
# n is 
# e is the error term structure/
# edf is effective degrees of freedom
# k is number of regressors
# j is number of groups
# nrest is the number of restrictons to test
mcdesign <- expand.grid(n = c(100, 200, 500), # number of observations
                        x = c("norm"), # what distribution to pull regressors from
                        e = c("rt", "re2"), # error term structure
                        edf = c(5, 30), #  effective degrees of freedom if using the students t-test
                        k = c(.1, .25, .5),
                        j = c(.2), # ratio of regressors to n 
                        nrest = c("1", "n*k/2", "n*k-1"), stringsAsFactors = FALSE) # number of restrictions
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

#
rpval <- function(n, rx, px, re, j, k, nrst, het = FALSE) {
  kP <- (j+k) # composite regressor share
  kG <- n*k # regressors per group
  # makes a matrix with data drawn from either a normal or cauchy distributions with dimenions n x k-1
  x <- cbind(1, matrix(rx(kP-1), n, kP-1)) # matrix of n*(k-1) cauchy or normal draws
  # defaults to mean/location = 0, sd/scale = 1
  y <- if(het) {
    re(n) * (1 + px(x[,2]))
  } else re(n) # just also draws from either rt or re2?

  # need to edit this
  stats <- AllStats(y, X.null = x[,c(1:(kG-nrst),(kG+1):(2*kG-nrst)), drop = FALSE], X.alt = x)
  
  d <- data.frame(y, x)
  mfull <- lm(formula(paste("y ~ ", paste(paste("X", 1:3, sep = ""), collapse = " + "), "-1")), d)
  mrest <- lm(formula(paste("y ~ ", paste(paste("X", 1:2, sep = ""), collapse = " + "), "-1")), d)
  
  wald <- if(het) {
    waldtest(mfull, mrest, vcov = vcovHC, test = "Chisq")[2,4]
  } else {
    pchisq(nrst*stats[1], nrst, lower.tail = FALSE)
  }
  
  c("F"    = pf(stats[1], nrst, n - k, lower.tail = FALSE), 
    "N"    = pnorm(stats[2], lower.tail = FALSE),          
    "Wald" = wald)
}              


domc <- function(mcdesign, nsim, het = FALSE, size = 0.05) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      rx <- eval(parse(text = paste("r", x, sep = ""))) # rnorm or rcauchy gives draws from the distribution
      px <- eval(parse(text = paste("p", x, sep = ""))) # pnorm gives distribution function
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      k <- k # number of regressors
      nrst <- eval(parse(text = nrest)) # nrest
      rpval(n, rx, px, re, j, k, nrst, het) #rpval...
    })) < size)
    data.frame(mcdesign[i,], stat = names(simavg), r.prob = simavg, row.names = seq_along(simavg))
  }))}


# functions we need
re2 <- function(n) rexp(n) - 1 # centered exponential distribution

AllStats <-
  function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
    n <- length(Y)
    k <- dim(X.alt)[2]
    nrst <- k - dim(X.null)[2]
    sdest <- sdf(Y, X.null, X.alt, P.null, P.alt)
    
    ## Finally, calculate and return the three different tests.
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

## homoskedastic monte carlo
mc.hom <- domc(mcdesign, nsim, FALSE)
## heteroskedastic monte carlo
# mc.het <- domc(mcdesign, nsim, TRUE)

save(mc.hom, mc.het, file = "makesizetable.Rdata")


# two cases, first balanced, first unbalanced... so we want to let T be varied based on n