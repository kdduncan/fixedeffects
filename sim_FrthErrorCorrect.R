setwd("~/papers/fixedeffects_reset")
set.seed(50014)
require(xtable)

# Functions
#####
sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects_reset/mc", full.names=TRUE), source)

re2 <- function(n) rexp(n) - 1

dataGen.innov <- function(n,t,a,re,innov){
  # data
  order <- c(length(a),ceiling(max(a)-1),0)
  a <- a-max(0,(ceiling(max(a))-1))
  y <- c()
  innov <- innov
  for(i in 1:n){
    innovt <- re(1000)
    innovrslt <- innov[(t*(i-1)+1):(i*t)]
    yt <- if (a == 0) {
      innovrslt
    } else{
      arima.sim(n = t, list(ar = a), innov = innovrslt, n.start = 1000, start.innov = innovt)
    }
    
    y <- c(y,yt[1:t])
  }
  return(cbind(y,innov))
}


a.est <- function(Y,t,W.null,W.alt){
  n <- length(Y)/t
  ols <- lm(Y ~ W.alt-1)
  ARp <- data.frame(Lead = ols$residuals[-seq(1,(n*t-t+1),by = t)], Lag = ols$residuals[-seq(t,(n*t),by = t)])
  a.coef <- lm(ARp$Lead ~ ARp$Lag-1)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function(x) ExpValueAR.input(x), lower = -.99, upper = .99)
  return(tryCatch({as.numeric(expInverse(a.coef$coef[1]))},error=function(e){NA}))
}

Second <- function(sigmasq,t,a){
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  apply(indices,1,function(x){a.fast.single(sigmasq,t,x[1],x[2],MA)})
}

a.fast.single <- function(sigmasq,t,s,u,MA){
  diff <- abs(s-u)
  
  return(sigmasq*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)]))
}

ind.mse <- function(x){
  return((x[1]-x[2])^{2})
}
ind.mse.pair <- function(x){
  return(x[1]*x[2])
}
ind.fourth <- function(x){
  return((x[1]-x[2])^{4})
}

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
  
  snd.su <- (length(ids)-1)^{-1}*sum((X.s-Y.s)*(X.u-Y.u))
  snd.vw <- (length(ids)-1)^{-1}*sum((X.v-Y.v)*(X.w-Y.w))
  snd.sv <- (length(ids)-1)^{-1}*sum((X.s-Y.s)*(X.v-Y.v))
  snd.uw <- (length(ids)-1)^{-1}*sum((X.u-Y.u)*(X.w-Y.w))
  snd.sw <- (length(ids)-1)^{-1}*sum((X.s-Y.s)*(X.w-Y.w))
  snd.uv <- (length(ids)-1)^{-1}*sum((X.u-Y.u)*(X.v-Y.v))
  
  (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w))
  
  frth.pooled <- (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w))-(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv)
  
  return(frth.pooled)
}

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

frth.true.est <- function(a,t,re){
  
  
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))  
  
  AR <- arima.sim(model = list(ar = a),n = 10000, rand.gen = re,n.start = 5000)
  frth.true.mom <- c(1:dim(indices)[1])
  for(i in 1:length(frth.true.mom)){
    seq1 <- indices[i,1]-1
    seq2 <- indices[i,2]-1
    seq3 <- indices[i,3]-1
    seq4 <- indices[i,4]-1
    
    bench <- max(seq1,seq2,seq3,seq4)
    frth.true.mom[i] <- mean(AR[seq(1+seq1,9996-(bench-seq1),4)]*AR[seq(1+seq2,9996-(bench-seq2),4)]
                             *AR[seq(1+seq3,9996-(bench-seq3),4)]*AR[seq(1+seq4,9996-(bench-seq4),4)])
  }
  return(frth.true.mom)
}

snd.true.est <- function(a,t,re){
  
  snd <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))  
  
  AR <- arima.sim(model = list(ar = a),n = 10000, rand.gen = re,n.start = 5000)
  snd.true.mom <- c(1:dim(snd)[1])
  for(i in 1:length(snd.true.mom)){
    seq1 <- snd[i,1]-1
    seq2 <- snd[i,2]-1
    
    snd.true.mom[i] <- mean(AR[seq(1+seq1,9996-seq2-1,1)]*AR[seq(1+seq2,9996-seq1-1,1)])
  }
  return(snd.true.mom)
}

all_stats <- function(n,t,a,re,W.null,W.alt,P.null,P.alt,snd.true,frth.true){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.null <- Y
  err.ols <- Y-crossprod(P.alt,Y)
  
  ### Second Moments
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  
  # second moments subsample

  snd.subsample <- apply(indices,1,function(x){mean(replicate(1,snd.boot.ind(err.null,t,x[1],x[2])))})
  
  # second moments analytic

  arP <- err.ols[seq(t,n*t,by = t)] - ar*err.ols[seq(1,(n*t-t+1),by = t)]
  
  sigma.est <- mean(arP^2)/omega[1] 
  
  snd.analytic <- Second(sigma.est,t,a)
  # fourth moments subsample
  
  frth.indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
  
  frth.subsample <- apply(frth.indices,1,function(x){mean(replicate(1,frth.boot.ind(err.null,t,x[1],x[2],x[3],x[4])))})
  
  # fourth moments analytic
  
  mu.est <- FourthErrEstimation(arP,sigma.est,omega[1],omega[2],omega[3])
  
  frth.analytic <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est,mu.est,ar)))})
  
  
  return(c(a.mean = ar-a, a.var = round((ar-a)^2,4),
           snd.sub.mean = round(mean(snd.subsample-snd.true),4), snd.sub.var = round(mean((snd.subsample-snd.true)^2),4),
           snd.analytic.mean = round(mean(snd.analytic-snd.true),4), snd.analytic.var = round(mean((snd.analytic-snd.true)^2),4),
           frth.sub.mean = round(mean(frth.subsample-frth.true),4),frth.sub.var = round(mean((frth.subsample-frth.true)^2),4),
           frth.analytic.mean = round(mean(frth.analytic-frth.true),4), frth.analytic.var = round(mean((frth.analytic-frth.true)^2),4)))
}

#####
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


# Monte Carlo Functions

a.mc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    tmp.dat <- unlist(with(mcdesign[i,], replicate(nsim, {
      W.alt <- diag(n) %x% rep(1,t)
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      Y <- dataGen(n,t,a,re)[,1]
      return(as.numeric(a.est(Y,t,W.null,W.alt))-a)
    })))
    
    data.frame(mcdesign[i,],mean = mean(tmp.dat), sd = sd(tmp.dat))
  }))
}


second.subsample.accuracy <- function(n,t,a,re){
  # data
  Y <- dataGen(n,t,a,re)[,1]
  
  err.null <- Y
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  
  snd.subsample <- apply(indices,1,function(x){mean(replicate(1,snd.boot.ind(err.null,t,x[1],x[2])))})
  
  c("second boot" = snd.subsample)
}

allmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    
    simavg <- rowMeans(with(mcdesign[i,], {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      W.alt <- diag(n) %x% rep.int(1,t)
      P.null <- P(W.null)
      P.alt <- P(W.alt)
      snd.true <- snd.true.est(a,t,re)
      frth.true <- frth.true.est(a,t,re)
      
      return(replicate(nsim,all_stats(n,t,a,re,W.null,W.alt,P.null,P.alt,snd.true,frth.true)))
    }))
    data.frame(c(mcdesign[i,], simavg))
  }))
}

sndpairmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      mean((second.subsample.accuracy(n,t,a,re)-rowMeans(replicate(1000,snd.true.est(a,t,re))))^2)
    })))
    data.frame(mcdesign[i,], stat = names(simavg),MSE = simavg, row.names = seq_along(simavg))
  }))
}

second.analytic.accuracy <- function(n,t,a,re,W.alt,P.alt){
  Y <- dataGen(n,t,a,re)[,1]
  W.null <- matrix(1,nrow = n*t, ncol = 1)
  ar <- a.est(Y,t,W.null,W.alt)
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.ols <- Y-crossprod(P.alt,Y)
  
  arP <- err.ols[seq(t,n*t,by = t)] - ar*err.ols[seq(1,(n*t-t+1),by = t)]
  
  Snd <- mean(arP^2)/omega[1] 
  
  c("second moments" = Snd)
}

sndmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- mean(with(mcdesign[i,], replicate(nsim, {
      
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      snd.true <- mean(re(10000)^2)
      
      W.alt <- diag(n) %x% rep.int(1,t)
      P.alt <- P(W.alt)

      second.analytic.accuracy(n,t,a,re,W.alt,P.alt)-mean(re(10000)^2)
    })))
    data.frame(mcdesign[i,], error = simavg, row.names = seq_along(simavg))
  }))
}


frth.subsample.accuracy <- function(n,t,a,re,P.null){
  
  Y <- dataGen(n,t,a,re)[,1]
  
  err.null <- Y
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
  
  Frth.boot <- apply(indices,1,function(x){mean(replicate(500,frth.boot.ind(err.null,t,x[1],x[2],x[3],x[4])))})
  
  
  c("subsample Frth" = Frth.boot)
}

frth.subsample.mc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      n <- 500
      P.null <- P(matrix(1,nrow = n*t, ncol = 1))
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      #tmp <- arima.sim(n = 10000,list(ar = a),rand.gen=re)
      
      frth.subsample.accuracy(n,t,a,re,P.null)
    })))
    data.frame(mcdesign[i,], error = simavg)
  }))
}


Fourth.2 <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v),decreasing=TRUE)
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

fourth.moments.true.mc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$a), function(i) {
    
    simavg <- mean(with(mcdesign[i,], {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      
      frth.indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
      
      
      return(replicate(nsim,{ 
      mu <- mean(re(100000)^4)
      sigma <- mean(re(100000)^2)
      frth.analytic <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma,mu,a)))})
      frth.true <- frth.true.est(a,t,re)
      return(mean(frth.analytic-frth.true))
      }))
    }))
    data.frame(mcdesign[i,], error = simavg, row.names = seq_along(simavg))
  }))
}





mcdesign.short.2 <- expand.grid(e = c("rt","re2"),
                              edf = c(8,25),
                              a = c(-.1,0,.5,.8),
                              stringsAsFactors = FALSE)
mcdesign.short.2$edf <- ifelse(mcdesign.short.2$e != "rt", NA, mcdesign.short.2$edf)
mcdesign.short.2 <- unique(mcdesign.short.2)
row.names(mcdesign.short.2) <- seq_along(mcdesign.short.2$a)



error.results <- function(n,t,a,re){
  
  innov <- re(n*t)
  
  
  
  #dat <- dataGen.innov(n,t,a,re,innov)
  dat <- dataGen(n,t,a,re)
  
  Y <- dat[,1]
  e.true <- dat[,2]
  
  arP.true <- Y[-seq(1,n*t,by = t)] - a*Y[-seq(t,n*t,by = t)]
  
  est.error <- arP.true - e.true[-seq(1,n*t,by = t)]
  
  sigma.re.true <- mean(innov^2)
  mu.re.true <- mean(innov^4)
  
  sigma.est <- mean(arP.true^2)
  mu.est <- mean(arP.true^4)
  
  sigma.e.true <- mean(e.true^2)
  mu.e.true <- mean(e.true^4)
  
  #omega <- OmegaCalcSymmetric(n,t,a,P.alt)
  
  #err.ols <- Y-crossprod(P.alt,Y)
  
  #arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - a*err.ols[-seq(t,n*t,by = t)]

  #hist(arP.true-e.true[-seq(1,(n*t-t+1),by = t)])
  #max(arP.true-e.true[-seq(1,(n*t-t+1),by = t)])
  #sigma.est <- mean(arP^2)/omega[1] 

  
  #mu.est <- FourthErrEstimation(arP,sigma.true,omega[1],omega[2],omega[3])

  


  
  return(c(mean.error = mean(est.error),snd.error = sigma.est-sigma.re.true,snd.re = sigma.re.true,frth.error = mu.est-mu.re.true,mu.re = mu.re.true))
}
mu.true.mc <- function(mcdesign,n,t,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$a), function(i) {
    simavg <- rowMeans(with(mcdesign[i,],replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))

      
      error.results(n,t,a,re)
    })))
    data.frame(c(mcdesign[i,],simavg))
  }))
}

error.null <- function(n,t,a,re){
  
  pull.one <- re(n*t)
  pull.two <- re(n*t)
  
  sigma.1 <- mean(pull.one^2)
  sigma.2 <- mean(pull.two^2)
  
  mu.1 <- mean(pull.one^4)
  mu.2 <- mean(pull.two^4)
  

  
  
  
  return(c(diff.sigma = sigma.1 - sigma.2, diff.mu = mu.1-mu.2))
}
mu.null.mc <- function(mcdesign,n,t,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$a), function(i) {
    simavg <- apply(with(mcdesign[i,],replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      
      error.null(n,t,a,re)
    })),1,function(x) { quantile(x,probs = c(0.025,.975))})
    data.frame(c(mcdesign[i,], sigma.2.5 = simavg[1],sigma.97.5 = simavg[2],mu.2.5 = simavg[3],mu.97.5 = simavg[4]))
  }))
}


# MC Simulations
ptm <- proc.time()
nsim <- 1000
error.quartiles <- mu.null.mc(mcdesign.short.2,1000,3,nsim)
frthmom.n1000 <- mu.true.mc(mcdesign.short.2,1000,3,nsim)
allstatsrslts <- allmc(mcdesign,nsim)
proc.time() - ptm

#allstatsrslts.long <- allstatsrslts
#amcrslts <- a.mc(mcdesign,nsim)

#xtable(allstatsrslts)
  
#snd.subsample.mc <- sndpairmc(mcdesign,nsim)

#snd.analytic.mc <- sndmc(mcdesign,nsim)

