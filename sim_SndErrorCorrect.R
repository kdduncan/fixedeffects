# This program follows the results of Lemma 2.1 to estimate the second moments of a variety of
# AR(1) processes and judge the efficiency of the proof.  
require(gtools)
setwd("~/papers/fixedeffects_reset")

# Canned Functions
##################

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects_reset/mc", full.names=TRUE), source)

re2 <- function(n) rexp(n) - 1

snd.calc <- function(sigsq,a,s,u){
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  sigsq*sum(MA[1:(length(MA)-abs(s-u))]*MA[(1+abs(s-u)):length(MA)])
}

# New Functions
###############

a.est <- function(Y,t,W.null){
  n <- length(Y)/t
  ols <- lm(Y ~ W.null-1)
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  ARp <- data.frame(Lead = ols$residuals[-seq1], Lag = ols$residuals[-seq2])
  a.coef <- OLS(ARp$Lead,ARp$Lag)
  #ExpValueAR.input <- ExpValueAR(t,W.null)
  #expInverse <- inverse(function (x) ExpValueAR.input(x), lower = -.99, upper = .99)
  #ar <- as.numeric(expInverse(a.coef))
}
ind.mse.pair <- function(x){
  return(x[1]*x[2])
}
snd.boot.ind <- function(x,t,s,u){
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  return((length(ids)-1)^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))
}

analytic.snd <- function(a,sigmasq,s,u){
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  sigmasq*sum(MA[1:(length(MA)-abs(s-u))]*MA[(1+abs(s-u)):(length(MA))])
}

snd.true.est <- function(a,t,re){
  
  snd <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))  
  
  if(a == 0){
    AR <- re(10000)
  } else{
    AR <- arima.sim(model = list(ar = a),n = 10000, rand.gen = re,n.start = 5000)
  }
  snd.true.mom <- c(1:dim(snd)[1])
  for(j in 1:length(snd.true.mom)){
    seq1 <- snd[j,1]-1
    seq2 <- snd[j,2]-1
    
    snd.true.mom[j] <- mean(AR[seq(1+seq1,9996-seq1,4)]*AR[seq(1+seq2,9996-seq2,4)])
  }
  return(snd.true.mom)
}


# design matrix
###############

mcdesign <- expand.grid(n = c(250,500),
                        t = 2,
                        e = c("rt"),
                        edf = c(8),
                        a = c(0.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)


# MC Setup
###########

## subsampling

second.subsample.accuracy <- function(n,t,a,re,P.null){
  # data
  Y <- dataGen(n,t,a,re)[,1]
  
  err.null <- Y
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  
  snd.subsample <- apply(indices,1,function(x){mean(replicate(500,snd.boot.ind(err.null,t,x[1],x[2])))})

  c("second boot" = snd.subsample)
}


sndpairmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      P.null <- P(matrix(1,nrow = n*t, ncol = 1))
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      second.subsample.accuracy(n,t,a,re,P.null)-rowMeans(replicate(1000,snd.true.est(a,t,re)))
    })))
    data.frame(mcdesign[i,], stat = names(simavg),error = simavg, row.names = seq_along(simavg))
  }))
}


## analytic second moments

second.analytic.accuracy <- function(n,t,a,re,omega,W.alt,P.alt){
  Y <- dataGen(n,t,a,re)
  #ar <- a.est(Y[,1],t,W.null)
  
  err.ols <- Y-crossprod(P.alt,Y)
  
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - a*err.ols[-seq(t,n*t,by = t)]

  Snd <- mean(arP^2)/omega[1] 
    #SecondErrEstimation(arP,omega[1])
  
  c("second moments" = Snd)
}

sndmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- mean(with(mcdesign[i,], replicate(nsim, {
      
      #W.null <- matrix(1,nrow = n*t, ncol = 1)
      #P.null <- P(W.null)
      #omega <- OmegaCalcSymmetric(n,t,a,P.null)
      
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      snd.true <- mean(re(10000)^2)
      
      W.alt <- diag(n) %x% rep.int(1,t)
      P.alt <- P(W.alt)
      omega <- OmegaCalcSymmetric(n,t,a,P.alt)

      
      second.analytic.accuracy(n,t,a,re,omega,W.alt,P.alt)-mean(re(10000)^2)
    })))
    data.frame(mcdesign[i,], error = simavg, row.names = seq_along(simavg))
  }))
}



omega.sym <- OmegaCalcSymmetric(100,2,0.5,P(diag(100) %x% rep.int(1,2)))
omega.full <- OmegaCalc(100,2,0.5,P(diag(100) %x% rep.int(1,2)))

# Simulation
############

nsim <- 10
snd.subsample.mc <- sndpairmc(mcdesign,nsim)

snd.analytic.mc <- sndmc(mcdesign,nsim)


plot(density(mc.analytic.rslts[1,]), main = "Distribution of Errors for Second Moments")
lines(density(mc.subsample.rslts[1,]), col = 2)

plot(density(mc.analytic.rslts[2,]))
lines(density(mc.subsample.rslts[2,]), col = 2)

plot(density(mc.analytic.rslts[3,]))
lines(density(mc.subsample.rslts[3,]), col = 2)


n <- 2000
t <- 2
a <- 0.5
re <- function(n){rt(n,8)}

density.plots <- function(n,t,a,re,nsim){
  W.alt <- diag(n) %x% rep.int(1,t)
  P.alt <- P(W.alt)
  omega <- OmegaCalcSymmetric(n,t,a,P.alt)
  snd.true <- rowMeans(replicate(1000,snd.true.est(a,t,re)))
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  
  mc.subsample.rslts.2 <- matrix(0,ncol = nsim, nrow = dim(indices)[1])
  mc.analytic.rslts.2 <- matrix(0,ncol = nsim, nrow = dim(indices)[1])
  
  replicate(nsim,function(n,t,a,re){
    
    Y <- dataGen(n,t,a,re)
    
    snd.subsample <- second.subsample.accuracy(n,t,a,re,P.null)
    
    sigma.est <- second.analytic.accuracy(n,t,a,re,omega,W.alt,P.alt)
    
    snd.analytic <- apply(indices,1,function(x){snd.calc(sigma.est,a,x[1],x[2])})
    
    
    mc.analytic.rslts.2[,i] <- snd.analytic-snd.true
    mc.subsample.rslts.2[,i] <- snd.subsample-snd.true
  })
}


plot(density(mc.analytic.rslts.2[1,]), main = "Distribution of Errors for Second Moments")
lines(density(mc.subsample.rslts.2[1,]), col = 2)

plot(density(mc.analytic.rslts.2[2,]))
lines(density(mc.subsample.rslts.2[2,]), col = 2)

plot(density(mc.analytic.rslts.2[3,]))
lines(density(mc.subsample.rslts.2[3,]), col = 2)

plot(density(mc.analytic.rslts[1,]))
lines(density(mc.analytic.rslts.2[1,]),col=2)
plot(density(mc.analytic.rslts[2,]))
lines(density(mc.analytic.rslts.2[2,]),col=2)
plot(density(mc.analytic.rslts[3,]))
lines(density(mc.analytic.rslts.2[3,]),col=2)

plot(density(mc.subsample.rslts[1,]))
lines(density(mc.subsample.rslts.2[1,]),col=2)
plot(density(mc.subsample.rslts[2,]))
lines(density(mc.subsample.rslts.2[2,]),col=2)
plot(density(mc.subsample.rslts[3,]))
lines(density(mc.subsample.rslts.2[3,]),col=2)

