set.seed(50014)
setwd("~/papers/fixedeffects_reset")
require(aod)
require(lmtest)
require(sandwich)

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects_reset/mc", full.names=TRUE), source)

## additional functions

### General Functions ###
ind.mse <- function(x){
  return((x[1]-x[2])^{2})
}
ind.mse.pair <- function(x){
  return(x[1]*x[2])
}
ind.fourth <- function(x){
  return((x[1]-x[2])^{4})
}
inverse <- function (f, lower = -.99, upper = .99) {
  function (y) uniroot((function (x) f(x) - y), lower = lower, upper = upper)[1]
}
expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)
ExpValueAR.input <- ExpValueAR(t,Z)
quickKron <- function(t,x){
  mat <- matrix(0,nrow = dim(z.mat)[2]*t,ncol = dim(z.mat)[2])
  for(i in 1:dim(z.mat)[2]){
    mat[(t*(i-1)+1):((t*(i-1)+t)),i] <- z.mat[,i]
  }
  return(mat)
}
expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)
Second <- function(t,s,Snd,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s))
  return(Snd*sum(MA[(1+abs(order[1]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[1]-order[2]))]))
}

# indexing accepting functions
snd.boot.ind <- function(x,t,s,u){
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  return((length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))
}
snd.samp.ind <- function(x,t,s,u){
  options(expressions=10000)
  indice <- combinations(length(x)/t,2, c(1:(length(x)/t)), repeats.allowed = FALSE)
  pair.s <- (x[t*(indice[,1]-1)+s]-x[t*(indice[,2]-1)+s])
  pair.u <- (x[t*(indice[,1]-1)+u]-x[t*(indice[,2]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  return(1/2*(choose(length(x)/t,2))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))
}
frth.samp.ind <- function(x,t,s,u,v,w){
  
  indice <- combinations(length(x)/t,2, c(1:(length(x)/t)), repeats.allowed = FALSE)
  X.s <- x[t*(indice[,1]-1)+s]
  Y.s <- x[t*(indice[,2]-1)+s]
  X.u <- x[t*(indice[,1]-1)+u]
  Y.u <- x[t*(indice[,2]-1)+u]
  X.v <- x[t*(indice[,1]-1)+v]
  Y.v <- x[t*(indice[,2]-1)+v]
  X.w <- x[t*(indice[,1]-1)+w]
  Y.w <- x[t*(indice[,2]-1)+w]
  
  snd.su <- (choose(length(x)/2,2))^{-1}*sum((X.s-Y.u)^2)
  snd.vw <- (choose(length(x)/2,2))^{-1}*sum((X.v-Y.w)^2)
  snd.sv <- (choose(length(x)/2,2))^{-1}*sum((X.s-Y.v)^2)
  snd.uw <- (choose(length(x)/2,2))^{-1}*sum((X.u-Y.w)^2)
  snd.sw <- (choose(length(x)/2,2))^{-1}*sum((X.s-Y.w)^2)
  snd.uv <- (choose(length(x)/2,2))^{-1}*sum((X.u-Y.v)^2)
  
  frth.pooled <- (choose(length(x)/2,2))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w)-2*(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv))
  
  return(frth.pooled)
}
frth.boot.ind <- function(x,t,s,u,v,w){
  
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  X.s <- x[t*(ids[,1]-1)+s]
  X.u <- x[t*(ids[,1]-1)+u]
  X.v <- x[t*(ids[,1]-1)+v]
  X.w <- x[t*(ids[,1]-1)+w]
  
  Y.s <- x[t*(ids[,2]-1)+s]
  Y.u <- x[t*(ids[,2]-1)+u]
  Y.v <- x[t*(ids[,2]-1)+v]
  Y.w <- x[t*(ids[,2]-1)+w]
  
  snd.su <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.u-Y.u))
  snd.vw <- (length(ids))^{-1}*sum((X.v-Y.v)*(X.w-Y.w))
  snd.sv <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.v-Y.v))
  snd.uw <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.w-Y.w))
  snd.sw <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.w-Y.w))
  snd.uv <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.v-Y.v))
  
  frth.pooled <- (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w)-2*(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv))
  
  return(frth.pooled)
}

# note F.fgls can be the same for both the FGLS and GLS version
a.est <- function(Y,t,W.null,W.alt){
  n <- length(Y)/t
  ols <- lm(Y ~ W.alt-1)
  ARp <- data.frame(Lead = ols$residuals[-seq(1,(n*t-t+1),by = t)], Lag = ols$residuals[-seq(t,(n*t),by = t)])
  a.coef <- lm(ARp$Lead ~ ARp$Lag-1)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function(x) ExpValueAR.input(x), lower = -.99, upper = .99)
  return(tryCatch({as.numeric(expInverse(a.coef$coef[1]))},error=function(e){NA}))
}



F.gls <- function(Y,t,W.null,W.alt,P.alt,P.null,C,a,glsVar){
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  return(sqrt(nrst/glsVar)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
F.gls.nomom <- function(Y,w.null,W.alt,P.alt,P.null,C,a){
  nobs <- length(Y)
  n <- nobs/t
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  ar <- a
  
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.ols <- Y-crossprod(P.alt,Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  P.alt <- P(C%*%W.alt)
  P.null <- P(C%*%W.null)
  stat.var <- StatVar(n,t,a,nrst,d,C,W.alt,P.alt,P.null,Snd,Frth)
  
  return(sqrt(nrst/stat.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
F.fgls <- function(Y,t,W.null,W.alt){
  
  nobs <- length(Y)
  n <- nobs/t
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  # construct OLS estimator for $\alpha$
  ar <- a.est(Y,t,W.alt,W.null)
  P.alt <- P(W.alt)
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.ols <- Y-crossprod(P.alt,Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  C <- diag(n) %x% chol(solve(VarCov(t,ar)))
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  fgls.var <- StatVar(n,t,ar,nrst,d,C,W.alt,P.alt,P.null,Snd, Frth)
  
  return(sqrt(nrst/fgls.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
F.boot.fgls <- function(Y,t,W.alt,W.null){
  nobs <- length(Y)
  n <- nobs/t
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  reg.alt <-lm(Y ~ W.alt - 1)
  reg.null <- lm(Y~W.null-1)
  
  snd <- expand.grid(c(1:t),c(1:t))
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  snd.boot.est <- apply(snd, MARGIN = 1, function(x) { snd.boot.ind(reg.null$residuals,t,x[1],x[2])})
  frth.boot.est <- apply(indices, MARGIN = 1, function(x) { frth.boot.ind(reg.null$residuals,t,x[1],x[2],x[3],x[4])})
  
  C <- diag(n) %x% chol(solve(matrix(snd.boot.est,nrow = t, ncol = t)))
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  # variance here is a bit more complciated
  A.s <- P.null+d*P.alt-d
  K <- c(1:dim(indices)[1])
  
  sndM <- expand.grid(c(1:t),c(1:t))
  diagSum <- 0
  for(i in 1:dim(sndM)[1]){
    diagSum <- diagSum+ A.s[sndM[i,1],sndM[i,1]]*A.s[sndM[i,2],sndM[i,2]]
  }
  diagSum <- n*diagSum
  
  for(i in 1:dim(indices)[1]){
    sq.1 <- seq(indices[i,1],(n-1)*t+indices[i,1], by = t)
    sq.2 <- seq(indices[i,2],(n-1)*t+indices[i,2], by = t)
    sq.3 <- seq(indices[i,3],(n-1)*t+indices[i,3], by = t)
    sq.4 <- seq(indices[i,4],(n-1)*t+indices[i,4], by = t)
    
    A.ts <- A.s[c(sq.1,sq.2)]
    A.uv <- A.s[c(sq.3,sq.4)]
    
    K[i] <- 0
    # I think this is wrong? I think I'm missing the sums.
    for(j in 1:dim(indices)[1]){
      K[i] <- K[i]+(frth.boot.est[j]*C[indices[i,1],indices[j,1]]*C[indices[i,2],indices[j,2]]*C[indices[i,3],indices[j,3]]*C[indices[i,4],indices[j,4]])*sum(A.s[cbind(sq.1,sq.2)]*A.s[cbind(sq.3,sq.4)])
    }
  }
  
  statVar <- nrst^{-1}*sum(K)-nrst^{-1}*(diagSum+2*sum((diag(n) %x% matrix(1,nrow = t, ncol = t))*A.s^2))+2*(1+d)
  return(sqrt(nrst/statVar)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
wald.test <- function(Y,t,a,C,W.alt){
  n <- length(Y)/t
  var <- t(W.alt)%*%solve(diag(n) %x% VarCov(t,a))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  return(sqrt(2*n)^{-1}*(W-n))
}
wald.fgls <- function(Y,t,W.null,W.alt,P.alt){
  
  n <- length(Y)/t
  
  # construct OLS estimator for $\alpha$
  ar <- a.est(Y,t,W.alt,W.null)
  reg.null <- lm(Y ~ W.null-1)
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.ols <- Y-crossprod(P.alt,Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  C <- diag(n) %x% chol(solve(Snd*VarCov(t,ar)))
  
  var <- t(W.alt)%*%solve(diag(n) %x% (Snd*VarCov(t,ar)))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  return(sqrt(2*n)^{-1}*(W-n))
}
wald.boot <- function(Y,t,W.alt,W.null){
  n <- length(Y)/t
  
  reg.null <- lm(Y ~ W.null-1)
  
  snd <- expand.grid(c(1:t),c(1:t))
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  snd.boot.est <- apply(snd, MARGIN = 1, function(x) { snd.boot.ind(reg.null$residuals,t,x[1],x[2])})
  frth.boot.est <- apply(indices, MARGIN = 1, function(x) { frth.boot.ind(reg.null$residuals,t,x[1],x[2],x[3],x[4])})
  
  C <- diag(n) %x% chol(solve(matrix(snd.boot.est,nrow = t, ncol = t)))
  
  var <- t(W.alt)%*%solve(diag(n) %x% matrix(snd.boot.est,nrow=t,ncol=t))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  
  return(sqrt(2*n)^{-1}*(W-n))
}
wald.gls.robust <- function(n,t,a,nrst,d,C,W.alt,P.alt,P.null, Snd, Frth){
  
}
wald.fgls.robust <- function(Y,t,a,nrst,W.alt,W.null){
  n <- length(Y)/t
  
  # construct OLS estimator for $\alpha$
  ar <- a.est(Y,t,W.alt,W.null)
  omega <- OmegaCalcSymmetric(n,t,ar,P(W.alt))
  
  err.ols <- Y-crossprod(P(W.alt),Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  
  C <- diag(n) %x% chol(solve(Snd*VarCov(t,ar)))
  
  P.alt <- P(C%*%W.alt)
  
  var <- t(W.alt)%*%solve(diag(n) %x% (Snd*VarCov(t,ar)))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  stat.var <- StatVarW(n,t,a,nrst,C,W.alt,P.alt, Snd, Frth)
  return(sqrt(n/stat.var)^{-1}*(W/n-1))
}

re2 <- function(n) rexp(n) - 1

all.stats.base <- function(Y,t,W.alt,P.alt,W.null.P.null){
  n <- length(Y)/t
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  #naive
  ols.null <- Y - crossprod(P.null, Y)
  ols.alt  <- Y - crossprod(P.alt,  Y)
  

  
  F.test <- (nrst/(2*(1+n/(n*(t-1)))))^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-1)
  
  #var <- (crossprod(ols.alt)/(n*(t-1)))^(-1)*t(W.alt)%*%solve(diag(n) %x% VarCov(t,a))%*%W.alt
  #Waldgls <- (nrst/(2*(1+n/(n*(t-1)))))^(1/2)*(1/(nrst)*t(ols.alt$coefficients)%*%var%*%ols.alt$coefficients-1)
  
  
  return(c(F.test))
} 

n <- 1000
t <- 3
a <- 0.5

re <- function(n){rt(n,12)}
snd <- mean(re(10000000)^2)
#C.gls.og <- chol(solve(VarCov(t,a)))
C.gls <- diag(n) %x% chol(solve(snd*VarCov(t,a)))

#re <- rnorm
W.alt <- diag(n) %x% rep(1,t)
W.null <- matrix(1,nrow = n*t)
P.alt <- P(C.gls%*%W.alt)
P.null <- P(C.gls%*%W.null)

nsim <- 1000
gls <- replicate(nsim,{
  Y <- dataGen(n,t,a,re)[,1]
  Y <- crossprod(t(C.gls),Y)
  all.stats.base(Y,t,C.gls,W.alt,P.alt,W.null.P.null)
  
})

fgls <- replicate(nsim,{
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  C.fgls <- diag(n) %x% chol(solve(VarCov(t,ar)))
  
  Y <- dataGen(n,t,ar,re)[,1]
  return(c(ar-a,all.stats.base(Y,t,ar,C.fgls,W.alt,W.null)))
  
})

plot(density(1/sd(gls)*gls),main = "GLS Tests")
#lines(density(gls[2,]),col=2)
lines(density(re(1000000)),col=3)

#a0.gls <- gls
#a.5.gls <- gls

plot(density(1/sd(a0.gls)*a0.gls),main = "GLS Tests")
lines(density(1/sd(a.5.gls)*a.5.gls),col = 2)

plot(density(1/var(fgls[1,])*fgls[1,]),main = "GLS Tests")

plot(density(1/var(fgls[2,])*fgls[2,]),main = "GLS Tests")
lines(density(1/var(fgls[3,])*fgls[2,]),col=2)
lines(density(re(10000000)),col=3)


all.stats <- function(Y,t,W.alt,W.null,P.alt,C,a){
  n <- length(Y)/t

  #naive
  ols.naive <- lm(Y ~ W.alt-1)
  wald.naive <- sqrt(2*n)^{-1}*(t(ols.naive$coefficients)%*%vcov(ols.naive)%*%ols.naive$coefficients-n)
  
  #gls
  ls.gls <- lm(C%*%Y ~ C%*%W.alt-1)
  wald.g <- sqrt(2*n)^{-1}*(t(ls.gls$coefficients)%*%solve(vcov(ls.gls))%*%ls.gls$coefficients-n)
  
  #fgls
  ar <- a.est(Y,t,W.alt,W.null)
  C.fgls <- diag(n) %x% chol(solve(VarCov(t,ar)))
  ls.fgls <- lm(C.fgls%*%Y ~ C.fgls%*%W.alt-1)
  wald.f <-  sqrt(2*n)^{-1}*(t(ls.fgls$coefficients)%*%solve(vcov(ls.fgls))%*%ls.fgls$coefficients-n)
  
  ### Robust Estimators
  #f.gls <- F.gls(Y,t,W.null,W.alt,P.alt,P.null,C,a,gls.var)
  #fgls.nomom <- F.gls.nomom(Y,W.null,W.alt,P.alt,P.null,C,a)
  #f.fgls <- F.fgls(Y,t,W.null,W.alt)
  #f.boot.fgls <- F.boot.fgls(Y,t,W.alt,W.null)
  wald.gls.robust <- wald.test(Y,t,a,C,W.alt)
  wald.fgls.robust <- wald.fgls(Y,t,W.null,W.alt,P.alt)
  #wald.b.robust <- wald.boot(Y,t,W.null,W.alt)

  return(c(wald.naive, wald.g, wald.f,wald.gls.robust,wald.fgls.robust))
}

#################
### MC DESIGN ###
#################

# design matrix
mcdesign <- expand.grid(n = c(250,1000),
                        t = 3,
                        e = c("rt","re2"),
                        edf = c(8,25),
                        a = c(-.1,.5,.8),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

#####
# accurately calculate \sigma_{\eta}^{2} and \mu_{4,\eta} under a variety of DGPs
####
moments.accuracy <- function(n,t,a,re,snd.true,frth.true,W.alt,W.null){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }

  # construct OLS estimator for $\alpha$
  omega <- OmegaCalcSymmetric(n,t,ar,P(W.alt))
  
  err.ols <- Y-crossprod(P(W.alt),Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  c("second moments" = Snd-snd.true, "fourth moments" = Frth-frth.true)
}

mommc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      W.alt <- diag(n) %x% rep.int(1,t)
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      P.alt <- P(W.alt)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      snd.true <- mean(re(10000)^2)
      frth.true <- mean(re(10000)^4)
      moments.accuracy(n,t,a,re,snd.true,frth.true,W.alt,W.null)
    })))
    data.frame(mcdesign[i,], stat = names(simavg), error = simavg, row.names = seq_along(simavg))
  }))
}

nsim <- 1000
n <- 1000
t <- 3
a <- 0
re <- re2
snd.true <- mean(re2(10000)^2)
frth.true <- mean(re2(10000)^4)
W.alt <- diag(n) %x% rep(1,t)
W.null <- matrix(1,nrow = n*t)
mom.rep <- replicate(10,moments.accuracy(n,t,a,re,snd.true,frth.true,W.alt,W.null))



## fourth moments are still off for my estimators ?!?! what's going on.

snd.est <- function(Y,s,t,L){
  n <- length(Y)/L
  seq.1 <- seq(s,n*(L-1)+s,by = L)
  seq.2 <- seq(t,n*(L-1)+t,by=L)
  
  return(mean(Y[seq.1]*Y[seq.2]))
}
frth.est <- function(Y,s,t,u,v,L){
  n <- length(Y)/L
  seq.1 <- seq(s,n*(L-1)+s,by = L)
  seq.2 <- seq(t,n*(L-1)+t,by=L)
  seq.3 <- seq(u,n*(L-1)+u,by=L)
  seq.4 <- seq(v,n*(L-1)+v,by=L)
  
  return(mean(Y[seq.1]*Y[seq.2]*Y[seq.3]*Y[seq.4]))
}

Fourth.2 <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  return((Frth-3*Snd^2)*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
                            *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
                            *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
                            *MA[1:(length(MA)-abs(order[1]-order[4]))])
         +Snd^2*(sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
                 *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
                 +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
                 *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
                 +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
                 *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))])))
}

# calculate F/Wald tests

rpval <- function(n,t,a,W.alt,W.null,P.alt,re) {
  snd <- var(re(100000))
  C <- diag(n) %x% chol(solve(snd*VarCov(t,a)))
  
  y <- dataGen(n,t,a,re)[,1]
  stats <- all.stats(y,t,W.alt,W.null,P.alt,C,a)
  
  
  c("test.base"    = pnorm(stats[1], lower.tail = FALSE))
  ##, 
  #  "W.gls.nc" = pnorm(stats[2], lower.tail = FALSE),
  #  "w.fgls.nc" = pnorm(stats[3], lower.tail = FALSE),
  #  "W.gls.c" = pnorm(stats[4], lower.tail = FALSE),
  #  "W.fgls.c"    = pnorm(stats[4], lower.tail = FALSE))
}   

domc <- function(mcdesign, nsim, size = 0.05) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      W.alt <- diag(n) %x% rep.int(1,t)
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      P.alt <- P(W.alt)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      rpval(n,t,a,W.alt,W.null,P.alt,re)
       #rpval...
    })) < size)
    data.frame(mcdesign[i,], stat = names(simavg), r.prob = simavg, row.names = seq_along(simavg))
  }))}

nsim <- 10

#mc.mom <- mommc(mcdesign,nsim)
#mc.ar <- arpmc(mcdesign,nsim)
mc.test <- domc(mcdesign,nsim)

# chi sq convergence
plot(density(1/sqrt(2)*(rchisq(50000,1)-1)), main = "Convergence of Centered Chi Sq to Normal", xlim = c(-6,6))
lines(density(1/sqrt(2*3)*(rchisq(50000,3)-3)),col = "2")
lines(density(1/sqrt(2*10)*(rchisq(50000,10)-10)),col = "3")
lines(density(1/sqrt(2*30)*(rchisq(50000,30)-30)),col = "4")
lines(density(1/sqrt(2*75)*(rchisq(50000,75)-75)),col = "5")
lines(density(rnorm(50000)), col = "6")
legend("topleft", legend = c("1","3","10","30","75","Normal"), col=1:6, pch=1)

save(list = ls(all.names = TRUE), file = "5000GLS.RData", envir = .GlobalEnv)

