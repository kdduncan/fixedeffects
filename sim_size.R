
setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)

require(aod)

ExpValueAR.input <- ExpValueAR(t,Z)

## computational inverse
## given y, and f(x), computes x such that f(x) = y$

inverse = function (f, lower = -.99, upper = .99) {
  function (y) uniroot((function (x) f(x) - y), lower = lower, upper = upper)[1]
}

expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)

n <- 1500
t <- 3
a <- 0.5
re <- rnorm
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
Om <- diag(n) %x% VarCov(t,a)
C <- diag(n) %x% chol(solve(VarCov(t,a)))
P.null <- P(C%*%W.null)
P.alt <- diag(n) %x% P(chol(solve(VarCov(t,a)))%*%rep.int(1,t))

nsim <- 5000

rslt <- matrix(0, ncol = 1, nrow = nsim)

ptm <- proc.time()

#F.stat without variance correction
nobs <- n*t
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)
d <- nrst/(nobs-nreg)

#gls.var <- StatVarGLS(n,t,a,nrst,d,C,W.alt,P.alt,P.null)

simulateGLS <- function(n,t,a,nrst,d,C,W.alt,P.alt,P.null,gls.var){
  
  dat <- dataGen(n,t,a,re)
  
  Y.star <- C%*%dat[,1] 
  X.star.null <- crossprod(P.null, C%*%dat[,1])
  X.star.alt <- crossprod(P.alt,  C%*%dat[,1])
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  return(sqrt(nrst/gls.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}


simulateFGLS <- function(n,t,a,nrst,d,W.alt){
  dat <- dataGen(n,t,a,re)
  
  
  # construct OLS estimator for $\alpha$
  ols <- lm(dat[,1] ~ W.alt-1)
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  ARp <- data.frame(Lead = ols$residuals[-seq1], Lag = ols$residuals[-seq2])
  a.coef <- OLS(ARp$Lead,ARp$Lag)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)
  ar <- as.numeric(expInverse(a.coef))
  
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  err.ols <- dat[,1]-crossprod(P.alt,dat[,1])
  arP <- ols$residuals[-seq1] - ar*ols$residuals[-seq2]
  
  omega <- OmegaCalcSymmetric(n,t,a,P.alt)
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  C <- diag(n) %x% chol(solve(VarCov(t,ar)))
  P.null <- P(C%*%W.null)
  P.alt <- diag(n) %x% P(chol(solve(VarCov(t,ar)))%*%rep.int(1,t))
  
  Y.star <- C%*%dat[,1] 
  X.star.null <- crossprod(P.null, C%*%dat[,1])
  X.star.alt <- crossprod(P.alt,  C%*%dat[,1])
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  fgls.var <- StatVar(n,t,ar,nrst,d,C,W.alt,P.alt,P.null,Snd, Frth)
  
  return(sqrt(nrst/fgls.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
# just do GLS estimation right now
for(i in 1:nsim){
  
  # results
  rslt[i,1] <- simulateFGLS(n,t,a,nrst,d,W.alt)
  #rslt[i,2] <- sqrt(nrst/gls.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1)
  #rslt[i,3] <- drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1)
  #rslt[i,4] <- StatVar(n,t,ar,nrst,d,C,W.alt,P.alt,P.null)-gls.var
  #rslt[i,5] <- sqrt(nrst/rslt[i,3])*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1)
  #rslt[i,6] <- wald.test(t(W.alt) %*% solve(diag(n)%x%VarCov(t,a)) %*% W.alt,ols$coefficients, Terms = 1:n)$result$chi2[3]
  #rslt[i,7] <- wald.test(t(W.alt) %*% solve(diag(n)%x%VarCov(t,ar)) %*% W.alt,ols$coefficients, Terms = 1:n)$result$chi2[3]
}

# target for sqrt(nrst/gls.var) = 22.80085
# currently sqrt(nrst/gls.var.cor) = 22.35571
# so gls.var.cor is a little too large?

proc.time() - ptm

plot(density(rslt))

#jpeg('5000GLS.jpeg')
#plot(density(rslt[,2]), main = "GLS Convergence to Standard Normal")
curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
#dev.off()

#jpeg('1000FGLS.jpeg')
#plot(density(rslt), main = "FGLS Convergence to Standard Normal")
#curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
#dev.off()

#curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")

plot(density(rslt[,2]), main = "Theory Compared to Empirical Correction")
real <- density(1/sd(rslt[,3])*rslt[,3])
lines(real, col = "red")
#plot(density(rslt.total[,4]))
#curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
#plot(density(rslt.total[,5]))
#curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")


#save(list = ls(all.names = TRUE), file = "5000GLS.RData", envir = .GlobalEnv)

