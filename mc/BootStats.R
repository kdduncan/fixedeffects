own.boot.est.ar <- function(data,W.alt,W.null,P.alt,P.null,P.star){
  
  s <- max(data$s)
  n <- max(data$i)
  
  frth.indices <- expand.grid(c(1:s),c(1:s),c(1:s),c(1:s))
  ar <- NA
  
  while(is.na(ar)){
    index <- sample(1:n,n/2,replace=T)
    
    dat.tmp <- matrix(0,nrow = n/2*s,ncol = 1)
    for(i in 1:(n/2)){
      dat.tmp[((s*(i-1))+1):(s*i),] <- as.matrix(data[data$i == index[i],]$Y)
    }
    
    Y <- dat.tmp
    
    ar <- a.est(Y,s,W.null,W.alt)
  }
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  Omega.ar <- sigma.est.null*array(VarCov(s,ar))
  
  #frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  Omega.ar.mat <- matrix(Omega.ar,nrow=s,ncol=s)
  
  Sigma.ar <-  diag(n/2)%x% Omega.ar.mat
  
  mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  
  return(list("estar.mean" = Wald.ols.ar))
}

boot.sim.est.ar <- function(nsim,n,t,a,re,W.null,W.alt){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  data <- data.frame("i" = rep(1:n, each = t), "t" = rep(1:t,n),Y)
  
  W.alt.tmp <- diag(n/2) %x% rep.int(1,t)
  W.null.tmp <- matrix(1,nrow = n/2*t, ncol = 1)
  P.alt.tmp <- P(W.alt.tmp)
  P.null.tmp <- P(W.null.tmp)
  P.star.tmp <- P.alt.tmp-P.null.tmp
  
  boot.rslt <- replicate(nsim, own.boot.est.ar(data,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp))
  boot.rslt <- matrix(unlist(t(boot.rslt)),ncol = 1,nrow =nsim)
  
  var(boot.rslt[,1])
}

own.boot.pass.ar <- function(data,ar,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp){
  
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  index <- sample(1:n,n/2,replace=T)
  
  dat.tmp <- matrix(0,nrow = n/2*t,ncol = 1)
  for(i in 1:(n/2)){
    dat.tmp[((t*(i-1))+1):(t*i),] <- as.matrix(data[data$i == index[i],]$Y)
  }
  
  Y <- dat.tmp
  
  nobs <- length(Y)
  nreg <- ncol(W.alt.tmp)
  nrst <- nreg - ncol(W.null.tmp)
  
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt.tmp,Y)
  ols.null <- Y - crossprod(P.null.tmp, Y)
  
  sigma.est.null.og <- mean(ols.null^2)*(1-ar^2)
  mu.est.null.og <- Fourth.Recover(ols.null,sigma.est.null.og,ar,1,1,1,1)
  
  Omega.ar <- sigma.est.null.og*array(VarCov(t,ar))
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null.og,mu.est.null.og,ar)))})
  Omega.ar.mat.og <- matrix(Omega.ar,nrow=t,ncol=t)
  Sigma.ar <-  diag(n/2)%x% Omega.ar.mat.og
  mean.ar.target.og <- sum(diag(Sigma.ar%*%(P.star.tmp)/nrst))
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target.og))
  
  
  return(list("ogar.mean" = Wald.ols.ar))
  
}

boot.sim.pass.ar <- function(nsim,n,t,a,re,W.null,W.alt){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  data <- data.frame("i" = rep(1:n, each = t), "t" = rep(1:t,n),Y)
  
  W.alt.tmp <- diag(n/2) %x% rep.int(1,t)
  W.null.tmp <- matrix(1,nrow = n/2*t, ncol = 1)
  P.alt.tmp <- P(W.alt.tmp)
  P.null.tmp <- P(W.null.tmp)
  P.star.tmp <- P.alt.tmp-P.null.tmp
  
  boot.rslt <- replicate(nsim, own.boot.pass.ar(data,ar,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp))
  boot.rslt <- matrix(unlist(t(boot.rslt)),ncol = 1,nrow =nsim)
  
  var(boot.rslt[,1])
}
