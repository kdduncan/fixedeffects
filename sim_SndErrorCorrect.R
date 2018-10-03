# This program follows the results of Lemma 2.1 to estimate the second moments of a variety of
# AR(1) processes and judge the efficiency of the proof.  
require(gtools)
setwd("~/papers/fixedeffects_reset")

# Canned Functions
##################

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects_reset/mc", full.names=TRUE), source)

re2 <- function(n) rexp(n) - 1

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
                        e = c("rt","re2","rnorm"),
                        edf = c(8),
                        a = c(.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)


# MC Setup
###########


second.pair.accuracy <- function(n,t,a,re,P.null){
  # data
  Y <- dataGen(n,t,a,re)[,1]
  
  err.null <- Y
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  
  snd.subsample <- apply(indices,1,function(x){mean(replicate(500,snd.boot.ind(err.null,t,x[1],x[2])))})

  c("second boot" = snd.subsample)
}




# Simulation
############

nsim <- 10

mat.rslts <- array(0,c(nsim,3,4))

# with a t dist and 8 df, a = 0
# var = 8/6 = 1.333 and 0 on the diagonal
# with a t dist and 8 df, a = 0.5
# var11 = 8/6*1/(1-.5^2) = 1.7733
# var12 = .8888

for(i in 1:nsim){
  
    snd.i <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))  
    
    snd.true <- rowMeans(replicate(1000,snd.true.est(a,t,re))) 
    snd.true.parts <- matrix(0,nrow = dim(snd.i)[1], ncol = 4)
    snd.true.parts[,1] <- snd.true
    snd.true.parts[,4] <- snd.true
      
    snd.est <- c(1:dim(snd.i)[1])
    snd.parts <- matrix(0,nrow = dim(snd.i)[1], ncol = 4)
    
    x <- dataGen(5000,t,a,re)
    
    for(j in 1:dim(snd.i)[1]){
      s <- snd.i[j,1]
      u <- snd.i[j,2]
    
      ids <- matrix(sample(c(1:(dim(x)[1]/t)),dim(x)[1]/t, replace = FALSE),ncol =2)

      #(x.u - y.u)(x.s-y.s) = (x.u*x.s - x.u*y.s - y.u*x.s + y.u*y.s)
      pair.fst <- x[t*(ids[,1]-1)+u]*x[t*(ids[,1]-1)+s]
      pair.snd <- -x[t*(ids[,1]-1)+u]*x[t*(ids[,2]-1)+s]
      pair.thrd <- -x[t*(ids[,2]-1)+u]*x[t*(ids[,1]-1)+s]
      pair.frth <- x[t*(ids[,2]-1)+u]*x[t*(ids[,2]-1)+s]
    
      snd.est[j] <- 1/2*mean(pair.fst+pair.snd+pair.thrd+pair.frth)
      snd.parts[j,] <- c(mean(pair.fst),mean(pair.snd),mean(pair.thrd),mean(pair.frth))
    }

    
    mat.rslts[i,,] <- snd.true.parts - snd.parts
}


snd.true <- rowMeans(replicate(500,snd.true.est(a,t,re))) 



sndpairmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      P.null <- P(matrix(1,nrow = n*t, ncol = 1))
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      second.pair.accuracy(n,t,a,re,P.null)-rowMeans(replicate(1000,snd.true.est(a,t,re)))
    })))
    data.frame(mcdesign[i,], stat = names(simavg),error = simavg, row.names = seq_along(simavg))
  }))
}

nsim <- 5000
spairmcrslt <- sndpairmc(mcdesign,nsim)

## analytic second moments

second.accuracy <- function(n,t,a,re,snd.true,omega,W.alt,W.null,P.alt,P.null){
  Y <- dataGen(n,t,a,re)
  #ar <- a.est(Y[,1],t,W.null)
  
  # construct OLS estimator for $\alpha$
  
  err.ols <- Y
  #err.null <- Y-crossprod(P.null,Y)
  
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - a*err.ols[-seq(t,n*t,by = t)]
  #arP <- err.null[-seq(1,(n*t-t+1),by = t)] - a*err.null[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  
  c("second moments" = Snd-snd.true)
}

re2 <- function(n) rexp(n) - 1

sndmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- mean(with(mcdesign[i,], replicate(nsim, {
      
      W.alt <- diag(n) %x% rep.int(1,t)
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      P.null <- P(W.null)
      P.alt <- P(W.alt)
      omega <- OmegaCalcSymmetric(n,t,a,P.null)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      snd.true <- mean(re(10000)^2)
      
      second.accuracy(n,t,a,re,snd.true,omega,W.alt,W.null,P.alt,P.null)
    })))
    data.frame(mcdesign[i,], error = simavg, row.names = seq_along(simavg))
  }))
}

nsim <- 1000
anlytic.rslts <- matrix(0,nrow = 2*dim(mcdesign)[1],ncol = nsim)
for(i in 1:dim(mcdesign)[1]){
  anlytic.rslts[(2*(i-1)+1):(2*(i-1)+2),] <- as.matrix(with(mcdesign[i,], replicate(nsim, {
    
    W.alt <- diag(n) %x% rep.int(1,t)
    W.null <- matrix(1,nrow = n*t, ncol = 1)
    P.null <- P(W.null)
    P.alt <- P(W.alt)
    omega <- OmegaCalcSymmetric(n,t,a,P.null)
    re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
    snd.true <- mean(re(10000)^2)
    
    second.accuracy(n,t,a,re,snd.true,omega,W.alt,W.null,P.alt,P.null)
  })))
}

snd.mc <- sndmc(mcdesign,nsim)

# Data generation
n = 1000 # number of individuals
t = 5 # number of time periods we observe each individual
a <- 0.5 # proposed set of AR(1) coefficients to do the bias correction on

# these three vectors just track the empirically true bias correction
# that recovers the innovation process' second moments
# ideally my bias correction should be equal to the mean(first.term+second.term+third.term)
first.term <- c(1:nsim)
second.term <- c(1:nsim)
third.term <- c(1:nsim)
est.term <- c(1:nsim)

# design matrix is that the intercept changes for every
# individual
W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix
seq1 <- seq(1,(n*t-t+1),by = t)
seq2<- seq(t,(n*t),by = t)
aP.alt <- P.alt[,-seq1] - a*P.alt[,-seq2]
MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))

phiT <- toeplitz(MA[1:t])
phiT[lower.tri(phiT)] <- 0

# 2nd Error Correct
# for each i, we know the part of P.alt is ((i-1)*t+1):((i-1)*t+t),((i-1)*t+1):((i-1)*t+t)
# we can then construct projection matrices for each point
mid <- 0
for (i in 1:n){
  for(k in 1:(t-length(a))){
    mid <- mid +aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%phiT[k+length(a),]
  }
}
mid <- -2/(n*(t-length(a)))*mid

thrd <- matrix(0,t,t)
for (i in 1:n){
  for(k in 1:(t-length(a))){
    thrd <- thrd + aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%t(aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)])
  }
}
thrd <- 1/(n*(t-length(a)))*sum(diag(VarCov(t,a)%*%thrd))
# currently off by something like +/- 1e^{-4}. Very accurate!

nsim <- 1000
for(i in 1:nsim){
    # draw a sample. This function already assumes W.alt, and in the future need to
    # improve it to include W.null and beta.null for more general research designs
    dat <- dataGen(n,t,a,re)
    # calculate OLS errors
    #View(crossprod(P.alt,dat[,1])) is the same for each t-block as required.
    err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
    
    # Following Lemma 2.1 we only care about t = T, and since its an AR(1) process
    # the terms in t-1. So we construct our OLS residual based AR(1) sample.
    arP <- err.ols[-seq1] - a*err.ols[-seq2]
    
    # next we show that this ols based estimate agrees with equation (8)
    CrossProd <- crossprod(P.alt,dat[,1])[-seq1]

    #Calculate sample "in sample" perfect correction
    first.term[i] <- mean(dat[-seq1,2]^2)
    second.term[i] <- mean(-2*(1-a)*CrossProd*dat[-seq1,2])
    third.term[i] <- (1-a)^2*mean(CrossProd^2)
    est.term[i] <- mean(arP^{2})/(first.term[i]/first.term[i]+second.term[i]/first.term[i]+third.term[i]/first.term[i])
}

hist(var(re(10000))-est.term)
mean(var(re(10000))-est.term)
#hist(c(mid) - second.term)
#hist(c(thrd) - third.term)


jpeg('a5sndCorrect.jpg')
hist(as.vector(1-2*(1-a)*P.alt[1,1]+(1-a)^{2}*P.alt[1,1:t]%*%VarCov(t,a)%*%as.vector(P.alt[1:t,1]))-(first.term+second.term+third.term), xlab = "diff", main = "AR = 0.5, nsim = 500, n = 1000;\n Differences between finite sample and asymptotic theory")
dev.off()
