setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

re2 <- function(n) rexp(n) - 1

# design matrix
mcdesign <- expand.grid(n = c(250,50),
                        t = 5,
                        e = c("rt","re2","rnorm"),
                        edf = c(8),
                        a = c(.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)


# under the null we can point identify a.est anyway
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
    frth.true.mom[i] <- mean(AR[seq(1+seq1,9996-seq1,4)]*AR[seq(1+seq2,9996-seq2,4)]
                             *AR[seq(1+seq3,9996-seq3,4)]*AR[seq(1+seq4,9996-seq4,4)])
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
    
    snd.true.mom[i] <- mean(AR[seq(1+seq1,9996-seq1,4)]*AR[seq(1+seq2,9996-seq2,4)])
  }
  return(snd.true.mom)
}



## Pair c
frth.pair.accuracy <- function(n,t,a,re,P.null){

  # data
  Y <- dataGen(n,t,a,re)[,1]
  
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
  
  Frth.boot <- apply(indices,1,function(x){mean(replicate(2000,frth.boot.ind(err.null,t,x[1],x[2],x[3],x[4])))})
  #Snd <- mean(arP^2)
  
  
  c("subsample Frth" = Frth.boot)
}

nsim <- 2000
frth.subsample <- rowMeans(replicate(nsim, frth.pair.accuracy(n,t,a,re,P.null)))
frth.true <- rowMeans(replicate(nsim,frth.true.est(a,t,re))) 

test <- with(mcdesign[i,], replicate(nsim, {
  P.null <- P(matrix(1,nrow = n*t, ncol = 1))
  re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
 
  frth.pair.accuracy(n,t,a,re,P.null)}))

rslts <- matrix(0,nrow = 5*dim(mcdesign)[1],ncol = nsim)
for(i in 1:dim(mcdesign)[1]){
  rslts[(5*(i-1)+1):5*i,] <- as.matrix(with(mcdesign[i,], replicate(nsim, {
    P.null <- P(matrix(1,nrow = n*t, ncol = 1))
    re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
    tmp <- arima.sim(n = 10000,list(ar = a),rand.gen=re)
    
    Y <- dataGen(n,t,a,re)[,1]
    
  #  snd.true <- rowMeans(replicate(10000,snd.true.est(a,t,re)))
    
    
   # snd <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
    
    indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
    
    frth.pair.accuracy(n,t,a,re,P.null)-frth.true
  })))
}

test <-  replicate(nsim, {
  #P.null <- P(matrix(1,nrow = n*t, ncol = 1))
  #re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
  #tmp <- arima.sim(n = 10000,list(ar = a),rand.gen=re)
  
  Y <- dataGen(n,t,a,re)[,1]
  
  #  snd.true <- rowMeans(replicate(10000,snd.true.est(a,t,re)))
  frth.true <- rowMeans(replicate(10000,frth.true.est(a,t,re)))  
  
  # snd <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
  
  frth.pair.accuracy(n,t,a,re,P.null)-frth.true})

frthpairmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      P.null <- P(matrix(1,nrow = n*t, ncol = 1))
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      tmp <- arima.sim(n = 10000,list(ar = a),rand.gen=re)
      snd.true <- mean(tmp^2)
      
      second.pair.accuracy(n,t,a,re,snd.true,P.null)
    })))
    data.frame(mcdesign[i,], stat = names(simavg),error = simavg, row.names = seq_along(simavg))
  }))
}

nsim <- 2000
#spairmcrslt <- sndpairmc(mcdesign,nsim)


# number simulations for each proposed AR(1) process
nsim <- 200

n <- 750
t <- 5
a <- 0.5
W.null <- matrix(1,nrow = n*t, ncol = 1)
re <- rnorm # innovations 

W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix
seq1 <- seq(1,(n*t-t+1),by = t)
seq2<- seq(t,(n*t),by = t)
aP.alt <- P.alt[,-seq1] - a*P.alt[,-seq2]
MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))

phiT <- toeplitz(MA[1:t])
phiT[lower.tri(phiT)] <- 0

snd.mid <- 0
snd.thrd <- matrix(0,t,t)

om2.one <- 0
om2.two <-0
om2.three <- 0

om3.two <- 0
om3.three <- 0
om3.four <- 0
om3.five <- 0

for(k in 1:(t-length(a))){
  for (i in 1:n){
    snd.mid <- snd.mid+aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%phiT[k+length(a),]
    snd.thrd <- snd.thrd + aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%t(aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)])
    for(s in 1:t){
      om3.two <- sum(om3.two,ifelse(s >= k, aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*MA[1+s-(k+length(a))],0),na.rm=T)
      
      for(u in 1:t){
        om2.one <- om2.one + (aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]
                                *(sum(MA[1:(length(MA)-abs(s-u))]*MA[(1+abs(s-u)):length(MA)])-ifelse(min(s,u)>=k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))],0)))
        om3.three <- sum(om3.three,ifelse(s >= k+length(a) & u >= k+length(a),aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))],0),na.rm=T)
        for(v in 1:t){
          om2.two.one <- ifelse(s >= k+length(a),MA[1+s-(k+length(a))]*sum(MA[1:(length(MA)-abs(u-v))]*MA[(1+abs(u-v)):length(MA)]),0)-ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0)
          om2.two.two <- ifelse(u >= k+length(a),MA[1+u-(k+length(a))]*sum(MA[1:(length(MA)-abs(s-v))]*MA[(1+abs(s-v)):length(MA)]),0)-ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0)
          om2.two.three <- ifelse(v >= k+length(a),MA[1+v-(k+length(a))]*sum(MA[1:(length(MA)-abs(u-s))]*MA[(1+abs(u-s)):length(MA)]),0)-ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0)
          om2.two <- sum(om2.two,aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*(om2.two.one + om2.two.two+om2.two.three),na.rm=T)
          
          om3.four <- sum(om3.four,ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0),na.rm=T)
          for(w in 1:t){
            # currently I'm not summing these across n. This is PROBABLY the mistake.
            om3.five <- om3.five +(FourthCrossMu(s,u,v,w,a)*aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+w),((i-1)*(t-1)+k)])
            om2.three <- om2.three + (FourthCrossSigma(s,v,u,w,a)
                                *aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+w),((i-1)*(t-1)+k)])
          }
        }
      }
    }
  }
}

### CURRENTLY CALCULATING FOR  K = 4.

# correction for second moment
omega1 <- (1-2/(n*(t-length(a)))*snd.mid+1/(n*(t-length(a)))*sum(diag(VarCov(t,a)%*%snd.thrd)))

# correction for fourth moment
omega2 <- 1/(n*(t-length(a)))*(6*om2.one-4*om2.two+om2.three)

# 6*(1-a)^2*(PZi[t,t]^2*sum(MA[2:length(MA)]^2)+sum(phiD)) = 7.55 != 1/n*6*om2.one = 0.83
# 12*(1-a)^3*(PZi[t,t]^3*sum(MA[2:length(MA)]^2)+PZi[t,t]*sum(phiD)) = 0.151 != 1/n*4*om2.two = 0.178
# om2.three/n = sumPi2 = 0.05315865
omega3 <- (1-1/(n*(t-length(a)))*4*om3.two+1/(n*(t-length(a)))*6*om3.three-1/(n*(t-length(a)))*4*om3.four+1/(n*(t-length(a)))*om3.five)
# none of these no longer line up
# 1/(n)*4*om3.two =4*(1-a)*PZi[t,t] = 0.4 =  0.4
# 1/(n)*6*om3.three = 0.06 = 6*(1-a)^2*PZi[t,t]^2 = 0.06
# 1/n*4*om3.four = 0.004 = 4*(1-a)^3*PZi[t,t]^3 = 0.04
# 1/n*om3.five = sumPi1

snd.est.term <- c(1:nsim)
frth.est.term <- c(1:nsim)

P.sym <- P(rep(1,t))
omega.sym <- OmegaCalcSymmetric(n,t,a,P.sym)

for(i in 1:nsim){
    dat <- dataGen(n,t,a,re)
    err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
    arP <- err.ols[-seq1] - a*err.ols[-seq2]
    #k = 4
    #arP <- arP[seq(4,n*(t-1),by = 4)]
    
    snd.est.term[i] <- mean(arP^{2})/omega1
    frth.est.term[i] <- (mean(arP^{4})-snd.est.term[i]*omega2)/omega3
}

hist(snd.est.term)
mean(snd.est.term)
hist(frth.est.term)
mean(frth.est.term)
plot(density(snd.est.term))
# with k = 4; 0.9990001
# 1.000275
# 1.000329
plot(density(frth.est.term))
# with k= 4, 3.008112
# 3.078671
# 3.095493
# so seems to be overcorrecting.
#missed <- (frth.est.term-3*omega3)/snd.est.term
#mean(missed)

#
jpeg("fourthMomentsfix.jpg")
plot(density(frth.est.term), main = "Fourth Moment Error Correction", sub = "Corrected")
lines(density(frth.est.term.4))
#hist(diff.total, main = "nsim = 850, n = 1000, a = 0.5, t = 3\n Fourth Moment")
dev.off()
