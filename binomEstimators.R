require(gtools)

setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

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
  X.s <- x[(ids[,1]-1)+s]
  X.u <- x[(ids[,1]-1)+u]
  X.v <- x[(ids[,1]-1)+v]
  X.w <- x[(ids[,1]-1)+w]
  
  Y.s <- x[(ids[,2]-1)+s]
  Y.u <- x[(ids[,2]-1)+u]
  Y.v <- x[(ids[,2]-1)+v]
  Y.w <- x[(ids[,2]-1)+w]
  
  snd.su <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.u-Y.u))
  snd.vw <- (length(ids))^{-1}*sum((X.v-Y.v)*(X.w-Y.w))
  snd.sv <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.v-Y.v))
  snd.uw <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.w-Y.w))
  snd.sw <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.w-Y.w))
  snd.uv <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.v-Y.v))
  
  frth.pooled <- (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w)-2*(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv))
  
  return(frth.pooled)
}

#### empirical test
n <- 1000
t <- 3
a <- 0.5
snd <- expand.grid(c(1:t),c(1:t))
frth <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))

snd.true <- apply(snd, MARGIN = 1, function(x) { Second(x[1],x[2],1,a)})
frth.true <- apply(frth,MARGIN = 1, function(x) { Fourth(x[1],x[2],x[3],x[4],1,3,a)})
frt.boot <- replicate(100,frth.bood.ind(x,t,s,u,v,w))
mc.boot <- apply(snd,MARGIN = 1, function(x) { replicate(100, snd.samp.ind(dataGen(250,3,a,rnorm)[,1],3,x[1],x[2]))})
mc.boot.demean <- mc.boot - as.vector(snd.true)
colMeans(mc.boot-snd.true)
mc.moments <- function(n,t,a){
  
  # generate data
  dat <- dataGen(n,t,a,rnorm)[,1]
  
  # calculate AR coefficient 
  ols <- lm(dat ~ W.alt-1)
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  ARp <- data.frame(Lead = ols$residuals[-seq1], Lag = ols$residuals[-seq2])
  a.coef <- OLS(ARp$Lead,ARp$Lag)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)
  ar <- as.numeric(expInverse(a.coef))
  
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  err.ols <- dat-crossprod(P.alt,dat)
  arP <- ols$residuals[-seq1] - ar*ols$residuals[-seq2]
  
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  

  
  
  snd <- expand.grid(c(1:t),c(1:t))
  frth <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  snd.analytic <- apply(snd,MARGIN = 1, function(x) { Second(x[1],x[2],Snd,ar)})
  frth.analytic <- apply(frth, MARGIN = 1, function(x) {Fourth(x[1],x[2],x[3],x[4],Snd,Frth,ar)})
  
  snd.true <- apply(snd, MARGIN = 1, function(x) { Second(x[1],x[2],1,a)})
  snd.boot.est <- apply(snd, MARGIN = 1, function(x) { snd.boot.ind(dat,t,x[1],x[2])})
  #snd.samp.est <- apply(snd, MARGIN = 1, function(x) { snd.samp.ind(dat,t,x[1],x[2])})
  frth.boot.est <- apply(frth, MARGIN = 1, function(x) { frth.boot.ind(dat,t,x[1],x[2],x[3],x[4])})
  #frth.samp.est <- apply(frth, MARGIN = 1, function(x) { frth.samp.ind(dat,t,x[1],x[2],x[3],x[4])})
  return(c(Snd,Frth,snd.analytic,frth.analytic,snd.boot.est,frth.boot.est))
}

# none of the binomial estimators, they are too computationally intensive to estimate
mc.rslt <- replicate(5000,mc.moments(1000,3,.5))
mc.true <- c(1,3,snd.true,frth.true,snd.true,frth.true)
target <- matrix(rep(mc.true,times = 5000), ncol = 5000,nrow= length(mc.true),byrow=FALSE)
mc.rslt.demean <- mc.rslt-target

mc.binom.moments <- function(n,t,a){
  
  # generate data
  dat <- dataGen(n,t,a,rnorm)[,1]
  
  #snd.boot.est <- apply(snd, MARGIN = 1, function(x) { snd.boot.ind(dat,t,x[1],x[2])})
  snd.samp.est <- apply(snd, MARGIN = 1, function(x) { snd.samp.ind(dat,t,x[1],x[2])})
  #frth.boot.est <- apply(frth, MARGIN = 1, function(x) { frth.boot.ind(dat,t,x[1],x[2],x[3],x[4])})
  frth.samp.est <- apply(frth, MARGIN = 1, function(x) { frth.samp.ind(dat,t,x[1],x[2],x[3],x[4])})
  return(c(snd.samp.est,frth.samp.est))
}


binom.rslt <- replicate(500,mc.binom.moments(500,3,.5))
bin.true <- c(snd.true,frth.true)
bin.target <- matrix(rep(bin.true,times = 500), ncol = 500,nrow= length(bin.true),byrow=FALSE)
bin.rslt.demean <- binom.rslt-bin.target


test <- replicate(300,mc.binom.moments(750,3,.5))
bin.true <- c(snd.true,frth.true)
bin.target <- matrix(rep(bin.true,times = 300), ncol = 300,nrow= length(bin.true),byrow=FALSE)
bin.rslt.demean.2 <- test-bin.target

plot(density(mc.rslt.demean[1,]), main = "Estimation of Innovation Second Moments")
plot(density(mc.rslt.demean[2,]), main = "Estimation of Innovation Fourth Moments")
plot(density(mc.rslt.demean[3,]), main = "Comparison of Second Moment Estimators")
lines(density(mc.rslt.demean[93,]), col = "red")
lines(density(bin.rslt.demean.2[1,]), col = "blue")
plot(density(mc.rslt.demean[12,]), main = "Comparison of Fourth Moment Estimators")
lines(density(mc.rslt.demean[102,]), col = "red")
lines(density(bin.rslt.demean[10,]), col = "blue")

save(list = ls(all.names = TRUE),file = "MCmomentsComparison.Rdata")


save(list = ls(all.names = TRUE),file = "MCmomentsComparison.Rdata")