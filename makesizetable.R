set.seed(1989)
nsim <- 2000

#### test notes ###
# running the mcdesign with nsim = 50 and n = 100 did not throw any errors (x3)
# running with n = 100,200, threw errors for n = 200, nrst = n*k-1 (x2): still says "50 or more warnings"
# 50: In sqrt((2 + 2 * scaleTerm + kEst * DAvg)/nrst) : NaNs produced
# on a third attempt a few showed up at the n*k/2 level

require(lmtest)
require(sandwich)

mcdesign <- expand.grid(n = c(100,200,600), # number of observations
                        x = c("norm","cauchy"), # what distribution to pull regressors from
                        e = c("rt", "re2"), # error term structure
                        edf = c(5, 30), #  effective degrees of freedom if using the students t-test
                        k = c(.1,.2,.4),
                        j = c(.02,.04,.1), # ratio of regressors to n
                        nrest = c("1", "j*k/2", "j*(k-1)"), stringsAsFactors = FALSE) # number of restrictions
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

rpval <- function(n, rx, px, re, j, k, nrst, het = FALSE) {
  # matrix that does group assignment
  g <- t(do.call("rbind", replicate(k, diag(j), simplify = FALSE)))
  g <- do.call("rbind", replicate(n/j, g, simplify = FALSE))
  
  # matrix of covariates
  x <- cbind(matrix(1,n,j), matrix(rx(n*j*(k-1)), n, j*(k-1)))
  
  # filters the matrix to be a series of binary variable assignments
  x <- x * g
  
  # dep variable
  y <- if(het) {
    re(n) * (1 + px(x[,2]))
  } else re(n)
  
  # calculates the f and normal approximation for now
  stats <- AllStats(y, X.null = x[,1:(j*k-nrst), drop = FALSE], X.alt = x)
  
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


### HOMOSKEDASTIC MONTE-CARLO ###

domc <- function(mcdesign, nsim, het = FALSE, size = 0.05) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      rx <- eval(parse(text = paste("r", x, sep = ""))) # rnorm or rcauchy gives draws from the distribution
      px <- eval(parse(text = paste("p", x, sep = ""))) # pnorm gives distribution function
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      k <- floor(1/j*k)
      j <- n*j
      nrst <- eval(parse(text = nrest)) # nrest
      rpval(n, rx, px, re, j, k, nrst, het) #rpval...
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