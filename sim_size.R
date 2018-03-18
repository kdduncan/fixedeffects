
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


n <- 100
t <- 5
a <- 0.5
re <- rnorm
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)

# this part only works as we have deterministic regressors.
Om <- diag(n) %x% VarCov(t,a)
#C <-chol(solve(Om))
C <- diag(n) %x% chol(solve(VarCov(t,a)))
P.null <- P(C%*%W.null)
P.alt <- diag(n) %x% P(chol(solve(VarCov(t,a)))%*%rep.int(1,t))

nsim <- 100
# variables I want to track
# distribution of "a.est" - 1
# distribution of "F.stat.gls" - 2
# variance of F.stat.gls variance - 3
# distribution of "F.stat.fgls" - 4
# variance of F.stat.fgls variance -5

rslt <- matrix(0, ncol = 7, nrow = nsim)

ptm <- proc.time()

#F.stat without variance correction
nobs <- length(dat[,1])
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)
d <- nrst/(nobs-nreg)

gls.var <- StatVarGLS(n,t,a,nrst,d,C,W.alt,P.alt,P.null)

for(i in 1:nsim){
  
  dat <- dataGen(n,t,a,re)
  
  # construct OLS estimator for $\alpha$
  ols <- lm(dat[,1] ~ W.alt-1)
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  ARp <- data.frame(Lead = ols$residuals[-seq1], Lag = ols$residuals[-seq2])
  a.coef <- OLS(ARp$Lead,ARp$Lag)
  
  # invert to get bias-corrected version
  Z <- W.null
  ExpValueAR.input <- ExpValueAR(t,Z)
  ar <- as.numeric(expInverse(a.coef))
  

  
  Y.star <- C%*%dat[,1] 
  X.star.null <- crossprod(P.null, C%*%dat[,1])
  X.star.alt <- crossprod(P.alt,  C%*%dat[,1])
  
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  # results
  rslt[i,1] <- ar - a
  rslt[i,2] <- sqrt(nrst/gls.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1)
  rslt[i,3] <- StatVar(n,t,ar,nrst,d,C,W.alt,P.alt,P.null)
  rslt[i,4] <- StatVar(n,t,ar,nrst,d,C,W.alt,P.alt,P.null)-gls.var
  rslt[i,5] <- sqrt(nrst/rslt[i,3])*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1)
  rslt[i,6] <- wald.test(t(W.alt) %*% solve(diag(n)%x%VarCov(t,a)) %*% W.alt,ols$coefficients, Terms = 1:n)$result$chi2[3]
  rslt[i,7] <- wald.test(t(W.alt) %*% solve(diag(n)%x%VarCov(t,ar)) %*% W.alt,ols$coefficients, Terms = 1:n)$result$chi2[3]
}

proc.time() - ptm

rslt.total <- rbind(rslt.total,rslt)
plot(density(rslt.total[,1]))
curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
plot(density(rslt.total[,2]))
curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
plot(density(rslt.total[,4]))
curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
plot(density(rslt.total[,5]))
curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")


save.image()

