n <- 100
k <- .1
j <- .2
nrest = c("1", "n*k/2", "n*k-1")

re2 <- function(n) rexp(n) - 1 # centered exponential distribution

cterm <-function(n, k, nrst)
  (n - k)^2 / (n - k - 2)^2 * (nrst + n - k - 2) / (n - k - 4) - 1 

test <- c(1:length(nrest))

for (i in 1:length(nrest)){
  nrst <- eval(parse(text = nrest))
  kP <- n*j*n*k # composite regressor share
  kG <- n*k # regressors per group
  x <- cbind(1, matrix(rnorm(kP-1), n, kP-1)) # matrix of n*(k-1) cauchy or normal draws
  X.null <- as.matrix(x[,c(1:(kG-nrst),(kG+1):(2*kG-nrst)), drop = FALSE])
  
  X.alt = as.matrix(x)
  Y <- re2(n)
  
  nreg <- ncol(X.alt)
  nerst <- nreg - ncol(X.null)

  scaleTerm <- cterm(nobs, nreg, nrst)
  DAvg <- drop(crossprod((1 + scaleTerm) * diag(P.alt) - diag(P.null) - scaleTerm) / nrst)
  kEst <- max(ekurtosis(Y, X.null, P.null), 0)
  test[i] <- sqrt((2 + 2*scaleTerm + kEst*DAvg) / nrst)
}
