nsim <- 1000
test.diff <- c(1:nsim)
mean.diff <- c(1:nsim)

n <- 100
t <- 3
a <- 0
re <- rnorm
#re <- function(n){rt(n,8)}

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)

snd.index <- expand.grid(c(1:t),c(1:t))
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))

MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
sigma.true <- mean(re(1000000)^2)
mu.true <- mean(re(1000000)^4)
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})
Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
Sigma <-  diag(n)%x% Omega.mat

mean.target <- sum(diag(Sigma%*%(P.alt-P.null)/nrst))

frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})


for(i in 1:nsim){
  

  
  all.dat <- dataGen(n,t,a,re)
  Y <- all.dat[,1]
  innov <- all.dat[,2]
  
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # compute final test statistics
  Wald.ols.raw <-nrst^(1/2)*drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))
  emp.wald <- nrst^(1/2)*(t(Y)%*%(P.alt-P.null)%*%Y)/nrst
  
  
  
    
  test.rslt[i] <- ifelse(abs(Wald.ols.raw-emp.wald)<.0000000005,1,0)
  mean.diff[i] <- emp.wald#Wald.ols.raw#-mean.target
}

sum(test.rslt)
hist(mean.diff-nrst^(1/2)*mean.target)
var(mean.diff-nrst^(1/2)*mean.target)

EasyVar <- function(mu,sig,n,t,P.star){
  frth.index <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  frth.index$mu <- mu
  frth.index$doubleSum <- DoubleSum(sig,t,P.star)
  frth.index$crossP <- apply(frth.index[,1:4],MARGIN = 1, function(x){P.star[x[1],x[2]]*P.star[x[3],x[4]]})
  
  1/n^2*((sum(frth.index$mu*n*frth.index$crossP)+sum(frth.index$doubleSum)))
}

DoubleSum <- function(sig,t,P.star){
  
  len <- sqrt(length(sig))
  Omega.mat <- matrix(sig,nrow = len, ncol = len)
  frth.index <- expand.grid(c(1:len),c(1:len),c(1:len),c(1:len))
  frth.index$sum <- 0
  
  for(i in 1:dim(frth.index)[1]){
    frth.index$sum[i] <- (Omega.mat[frth.index[i,1],frth.index[i,2]]*Omega.mat[frth.index[i,3],frth.index[i,4]]*n*OwnPSum(sig,1,n,t,frth.index[i,1],frth.index[i,2],frth.index[i,3],frth.index[i,4],P.star))
                          #+Omega.mat[frth.index[i,1],frth.index[i,3]]*Omega.mat[frth.index[i,2],frth.index[i,4]]*n*CrossPSum(sig,1,n,t,frth.index[i,1],frth.index[i,3],frth.index[i,2],frth.index[i,4],P.star)
                         # +Omega.mat[frth.index[i,1],frth.index[i,4]]*Omega.mat[frth.index[i,2],frth.index[i,3]]*n*CrossPSum(sig,1,n,t,frth.index[i,1],frth.index[i,4],frth.index[i,2],frth.index[i,3],P.star))
      #(Omega.mat[frth.index[i,1],frth.index[i,2]]*Omega.mat[frth.index[i,3],frth.index[i,4]]*n*OwnPSum(sig,1,n,t,frth.index[i,1],frth.index[i,2],frth.index[i,3],frth.index[i,4],P.star))
  }
  
  frth.index$sum
}

EasyVar(frth.true,Omega.true,n,t,P.alt-P.null)
