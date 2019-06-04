
n <- 500
t <- 3
a <- 0.5
re <- function(n){rt(n,8)}

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt - P.null

ar <- NA

while(is.na(ar)){
  Y <- dataGen(n,t,a,re)[,1]
  ar <- a.est(Y,t,W.null,W.alt)
}

# calculate test statistics
nobs <- length(Y)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

# estimate null and alt equations for OLS
ols.alt <- Y - crossprod(P.alt,Y)
ols.null <- Y - crossprod(P.null, Y)

sigma.est.null <- mean(ols.null^2)*(1-ar^2)
mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)

# Estimate Second Moments
snd.index <- expand.grid(c(1:t),c(1:t))

sigma.true <- mean(re(1000000)^2)
MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})

# second moment ar
Omega.ar <- sigma.est.null*array(VarCov(t,ar))

# snd.boot.ind
snd.boot.mat <- function(x,t,s,u){
  
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,1]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,1]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  mat.k.1 <- matrix(0,nrow = n*t,ncol = n*t)
  mat.k.2 <- matrix(0,nrow=n*t,ncol = n*t)
  for(i in 1:dim(ids)[1]){
    tmp.1 <- t*(ids[i,1]-1)+s
    tmp.2 <- t*(ids[i,2]-1)+u
    
    tmp.3 <- t*(ids[i,2]-1)+s
    tmp.4 <- t*(ids[i,1]-1)+u
    
    mat.k.1[cbind(tmp.1,tmp.2)] <- 1
    mat.k.2[cbind(tmp.3,tmp.4)] <- 1
  }
  A <- matrix(0,nrow = n*t,ncol = n*t)
  seq.1 <- seq(s,n*t,by = t)
  seq.2 <- seq(u,n*t,by=t)
  A[cbind(seq.1,seq.2)] <- 1
  
  P.mid <- (A-(mat.k.1+mat.k.2))
  P.corr <- t(diag(n*t)-P.null)%*%(A-(mat.k.1+mat.k.2))%*%(diag(n*t)-P.null)
  return(list("rslt" = (length(ids))^{-1}*t(x)%*%P.mid%*%x,"P" = P.mid,"P.corr" = P.corr)) 
}

Omega.gr.mat <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))

P.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
P.corr.fin <- matrix(0,nrow=n*t,ncol=n*t)
for(i in 1:dim(snd.index)[1]){
  tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
  tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
  tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
  
  P.corr.we <- P.corr.we + Omega.gr.mat[[i]]$P*tmp.sum
  P.corr.fin <- P.corr.fin <- Omega.gr.mat[[i]]$P.corr*tmp.sum
}

test <- 1/(nrst*n)*t(ols.null)%*%P.corr.we%*%ols.null
test.2 <- 1/(nrst*n)*t(Y)%*%t(diag(n*t)-P.null)%*%P.corr.we%*%(diag(n*t)-P.null)%*%Y
Omega.gr <- sapply(Omega.gr.mat, "[[", 1)
Sigma.gr <-  diag(n)%x%  matrix(Omega.gr,nrow=t,ncol=t)
mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))
#exacties!


