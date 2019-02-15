set.seed(50014)
setwd("~/papers/fixedeffects")
sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


n <- 11000
t <- 3
a <- 0
re <- function(n){rexp(n)-1}

snd.indices <- unique(sort(expand.grid(c(1:t),c(1:t))))
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
names(frth.indices) <- c("t","s","u","v")
frth.indices$diffts <- abs(frth.indices$t-frth.indices$s)+1
frth.indices$diffuv <- abs(frth.indices$u-frth.indices$v)+1
frth.indices$difftu <- abs(frth.indices$t-frth.indices$u)+1
frth.indices$diffsv <- abs(frth.indices$s-frth.indices$v)+1
frth.indices$difftv <- abs(frth.indices$t-frth.indices$v)+1
frth.indices$diffsu <- abs(frth.indices$s-frth.indices$u)+1


MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))

a.fast.single <- function(sigmasq,t,s,u,MA){
  diff <- abs(s-u)
  
  return(sigmasq*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)]))
}


## Fourth.2 is objectively closer, but still off

Fourth.2 <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  
  difftv <- abs(order[1]-order[4])
  diffsv <- abs(order[2]-order[4])
  diffuv <- abs(order[3]-order[4])
  
  diffts <- abs(order[1]-order[2])
  difftu <- abs(order[1]-order[3])
  diffuv <- abs(order[3]-order[4])
  diffsv <- abs(order[2]-order[4])
  diffsu <- abs(order[2]-order[3])
  
  return((Frth-3*Snd^2)*sum(MA[(1+difftv):length(MA)]
                            *MA[(1+diffsv):(length(MA)-abs(order[2]-order[1]))]
                            *MA[(1+diffuv):(length(MA)-abs(order[3]-order[1]))]
                            *MA[1:(length(MA)-difftv)])
         +Snd^2*(sum(MA[(1+difftv):length(MA)]*MA[1:(length(MA)-difftv)])
                 *sum(MA[(1+diffsu):length(MA)]*MA[1:(length(MA)-diffsu)])
                 +sum(MA[(1+diffts):length(MA)]*MA[1:(length(MA)-diffts)])
                 *sum(MA[(1+diffuv):length(MA)]*MA[1:(length(MA)-diffuv)])
                 +sum(MA[(1+difftu):length(MA)]*MA[1:(length(MA)-difftu)])
                 *sum(MA[(1+diffsv):length(MA)]*MA[1:(length(MA)-diffsv)])))
}

Fourth.partial <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v),decreasing=TRUE)
  return(Frth*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
                  *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
                  *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
                  *MA[1:(length(MA)-abs(order[1]-order[4]))]))
}


ARsndmom <- function(t,s,ARsim){
  order <- sort(c(t,s))
  
  seq1 <- ARsim[1:(length(ARsim)-4)]
  seq2 <- ARsim[(1+abs(order[1]-order[2])):(length(ARsim)+abs(order[1]-order[2])-4)]
  
  return(mean(seq1*seq2))
}

ARsnddatmom <- function(n,p,t,s,ARdatsim){
  order <- sort(c(t,s))
  
  seq1 <- seq(1,n*p,by=p)
  seq2 <- seq(1+abs(order[1]-order[2]),n*p,by=p)
  
  ar1 <- ARdatsim[seq1]
  ar2 <- ARdatsim[seq2]
  
  mean(ar1*ar2)
}

ARmom <- function(t,s,u,v,ARsim){
  order <- sort(c(t,s,u,v))
  
  seq1 <- ARsim[1:(length(ARsim)-4)]
  seq2 <- ARsim[(1+abs(order[1]-order[2])):(length(ARsim)+abs(order[1]-order[2])-4)]
  seq3 <- ARsim[(1+abs(order[1]-order[3])):(length(ARsim)+abs(order[1]-order[3])-4)]
  seq4 <- ARsim[(1+abs(order[1]-order[4])):(length(ARsim)+abs(order[1]-order[4])-4)]
  
  return(mean(seq1*seq2*seq3*seq4))
}

ARdatmom <- function(n,p,t,s,u,v,ARdatsim){
  order <- sort(c(t,s,u,v))
  
  seq1 <- seq(1,n*p,by=p)
  seq2 <- seq(1+abs(order[1]-order[2]),n*p,by=p)
  seq3 <- seq(1+abs(order[1]-order[3]),n*p,by=p)
  seq4 <- seq(1+abs(order[1]-order[4]),n*p,by=p)
  
  ar1 <- ARdatsim[seq1]
  ar2 <- ARdatsim[seq2]
  ar3 <- ARdatsim[seq3]
  ar4 <- ARdatsim[seq4]
  
  mean(ar1*ar2*ar3*ar4)
}



nsim <- 2000
sigma.rslt <- matrix(0,ncol=1,nrow=nsim)
mu.rslt <- matrix(0,ncol=1,nrow=nsim)
frth.rslt.mat <- matrix(0,ncol = dim(frth.indices)[1],nrow = nsim)
frth.rslt.mat.2<- matrix(0,ncol = dim(frth.indices)[1],nrow = nsim)
snd.rslt.mat <- matrix(0,ncol = dim(snd.indices)[1],nrow = nsim)
snd.rslt.mat.2 <- matrix(0,ncol = dim(snd.indices)[1],nrow = nsim)
for(i in 1:nsim){
  
  innovt <- re(1000)
  innovrslt <- re(10000)
  
  sigma.true <- mean(c(innovrslt,innovt)^2)
  sigma.rslt[i] <- sigma.true
  mu.true <- mean(c(innovrslt,innovt)^4)
  mu.rslt[i] <- mu.true
  
  innovt <- re(1000)
  innovrslt <- re(10000)
  ARsim <- if (a == 0) {
    innovrslt
  } else{
    arima.sim(n = 10000, list(ar = a), innov = innovrslt, n.start = 1000, start.innov = innovt)
  }
  
  Y <- dataGen(n,t,a,re)[,1]
  
  snd.rslt.mat[i,] <- apply(snd.indices,1,function(x){ARsnddatmom(n,t,x[1],x[2],Y)})
  snd.rslt.mat.2[i,]<- apply(snd.indices,1,function(x){ARsndmom(x[1],x[2],ARsim)})
  
  frth.rslt.mat[i,] <- apply(frth.indices,1,function(x){ARdatmom(n,t,x[1],x[2],x[3],x[4],Y)})
  frth.rslt.mat.2[i,] <- apply(frth.indices,1,function(x){ARmom(x[1],x[2],x[3],x[4],ARsim)})
  
}

sigma.true <- 1
mu.true <- 9
plot(density(re(10000000)),main="Innov PDF")
plot(density(sigma.rslt-sigma.true),main = "Innovation Sample Var around True Var")
plot(density(mu.rslt-mu.true),main = "Innovation Sample Mu around True Mu")

colMeans(snd.rslt.mat-snd.rslt.mat.2)
colMeans(snd.rslt.mat)-apply(snd.indices,1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA = c(1,ARMAtoMA(ar = a, lag.max = 3000)))})
colMeans(snd.rslt.mat.2)-apply(snd.indices,1,function(x){a.fast.single(sigma.true,t,x[1],x[2],c(1,ARMAtoMA(ar = a, lag.max = 3000)))})


colMeans(frth.rslt.mat-frth.rslt.mat.2)
colMeans(frth.rslt.mat)-apply(frth.indices,1,function(x){(Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a))/sigma.true})
colMeans(frth.rslt.mat.2)-apply(frth.indices,1,function(x){(Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a))/sigma.true})




nsim <- 10000
sigma.rslt <- matrix(0,ncol=1,nrow=nsim)
mu.rslt <- matrix(0,ncol=1,nrow=nsim)
for(i in 1:nsim){
  sigma.true <- mean(re(200000)^2)
  sigma.rslt[i] <- sigma.true
  mu.true <- mean(re(200000)^4)
  mu.rslt[i] <- mu.true
}
sigma.true <- 1
mu.true <- 9
plot(density(sigma.rslt-sigma.true),main = "Innovation Sample Var around True Var")
plot(density(mu.rslt-mu.true),main = "Innovation Sample Mu around True Mu")
