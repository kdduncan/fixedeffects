
n <- 500
t <- 3
a <- 0.5
#re <- rnorm
re <- function(n){rt(n,8)}

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt - P.null

ar <- NA

while(is.na(ar)){
  Y <- dataGen(n,t,a,re)[,1]
  ar <- a.est(Y,t,W.null,W.alt)
}

# calculate test statistics
nobs <- length(Y)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

# estimate null and alt equations for OLS
ols.alt <- Y - crossprod(P.alt,Y)
ols.null <- Y - crossprod(P.null, Y)

# estimate the variance under the alt??
#omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
#arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]

#sigma.est.correction <- SecondErrEstimation(arP,omega[1])
#mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])

sigma.est.null <- mean(ols.null^2)*(1-ar^2)
mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)



# Estimate Second Moments
snd.index <- expand.grid(c(1:t),c(1:t))

sigma.true <- mean(re(1000000)^2)
MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})

# second moment ar
Omega.ar <- sigma.est.null*array(VarCov(t,ar))

sigma.est.null.mat <- 1/(n*t)*t(ols.null)%*%(diag(n*t)*(1-ar^2))%*%ols.null
