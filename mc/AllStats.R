
ols.noNorm <- function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
  

  
  # generate data and ar.est
  
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  # required norm terms
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # calculate relevant moments
  # need sigma_gr mu_gr
  # matrix representation of Sigma_ar %*% P*
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})

  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  omega <- OmegaCalcSymmetric(n,t,ar,P.null)
  arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]
  
  sigma.est.null <- SecondErrEstimation(arP,omega[1])
  #mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
  #sigma.est.null <- (n*t)/(n*t-1)*mean(ols.null^2)*(1-ar^2)
  #mu.est.null <- (n*t)/(n*t-3)*Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)
  
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  Sigma.ar <-  diag(n)%x% Omega.ar.mat
  Sigma.gr <-  diag(n)%x% Omega.gr.mat
  
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))
  
  Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.tr.target))
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.gr.target))
  
  return(c("Wald.ols.tr" = Wald.ols.tr,
           "Wald.ols.ar" = Wald.ols.ar,
           "Wald.ols.gr" = Wald.ols.gr))
  
}

ols.stats <- function(n,s,a,Var.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp){
  
  # NORM TERM
  nrst <- ncol(W.alt) - ncol(W.null)
  
  # GENERATE DATA & ESTIMATE \hat \alpha
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,s,a,re)[,1]
    ar <- a.est(Y,s,W.null,W.alt)
  }
  
  # 
  ols.alt.reg <- lm(Y ~ W.alt-1)
  ols.null.reg <- lm(Y ~ W.null-1)
  
  ols.alt <- ols.alt.reg$residuals
  ols.null <- ols.null.reg$residuals
#  ols.alt <- Y - crossprod(P.alt,Y)
#  ols.null <- Y - crossprod(P.null, Y)
  
  
  # Test Variances
  snd.index <- expand.grid(c(1:s),c(1:s))
  frth.indices <- expand.grid(c(1:s),c(1:s),c(1:s),c(1:s))

  Var.ar <- var(unlist(replicate(100, own.boot.est.ar(data.frame("i" = rep(1:n, each = s),
              "s" = rep(1:s,n),Y),W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp))),na.rm=T)
  
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,n,s,x[1],x[2])}))
  # have checked through here re ParallelMethod w/ within() call. Went to bed at 12:00 am
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,s,x[1],x[2],x[3],x[4])})))

  
  #  CALCULATE MATRIX REPRESENTATION OF TEST STATS
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  P.ar.corr.we <- matrix(0,nrow=n*s,ncol=n*s)
  P.gr.corr.we <-  matrix(0,nrow=n*s,ncol=n*s)
  
  
  for(i in 1:dim(snd.index)[1]){
    diff <- abs(snd.index[i,1]-snd.index[i,2])
    
    tmp.ind.1 <- seq(snd.index[i,1],n*s,by=s)
    tmp.ind.2 <- seq(snd.index[i,2],n*s,by=s)
    tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
    
    P.ar.corr.we <-  P.ar.corr.we + (1/(n*s))*(diag(n*s)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
    
    P.gr.corr.we <- P.gr.corr.we+(1/n)*Omega.gr.all[[i]]$P*tmp.sum
    
  }
  P.gr.corr.we <- P.gr.corr.we
  P.gr.corr.fin <- t(diag(n*s)-P.null)%*%P.gr.corr.we%*%(diag(n*s)-P.null)
  
  P.ar.corr.we <- P.ar.corr.we
  P.ar.corr.fin <- t(diag(n*s)-P.null)%*%P.ar.corr.we%*%(diag(n*s)-P.null)
  
  Var.gr <- nrst*varest.sym(n,s,frth.indices,frth.gr,Omega.gr,((P.star-P.gr.corr.fin)/nrst))
  
  
  snd.index <- expand.grid(c(1:s),c(1:s))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,s,x[1],x[2],MA.true)})
  Omega.tr.mat <- matrix(Omega.true,nrow=s,ncol=s)
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  
  Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.tr.target)
  Wald.ols.ar.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.ar.corr.fin)/nrst)%*%Y)
  Wald.ols.gr.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.gr.corr.fin)/nrst)%*%Y)
  
  # NORMED TEST VALUES
  Wald.tr.norm <- 1/Var.tr^(1/2)*Wald.ols.tr.mat
  Wald.ar.norm <- 1/Var.ar^(1/2)*Wald.ols.ar.mat
  Wald.gr.norm <- 1/Var.gr^(1/2)*Wald.ols.gr.mat
  
  #return(c("Wald.ols.tr" = Wald.ols.tr.mat,"Wald.tr.norm" = Wald.tr.norm,
  #         "Wald.ols.ar" = Wald.ols.ar.mat,"Wald.ar.norm" = Wald.ar.norm,
  #         "Wald.ols.gr" = Wald.ols.gr.mat,"Wald.gr.norm" = Wald.gr.norm))
  
  return(c("Wald.tr.norm" = Wald.tr.norm,
           "Wald.ar.norm" = Wald.ar.norm,
           "Wald.gr.norm" = Wald.gr.norm))
  
}

ols.tr <- function(n,s,a,Var.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp){
  
  # NORM TERM
  nrst <- ncol(W.alt) - ncol(W.null)
  
  # GENERATE DATA & ESTIMATE \hat \alpha
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,s,a,re)[,1]
    ar <- a.est(Y,s,W.null,W.alt)
  }
  
  # 
  ols.alt.reg <- lm(Y ~ W.alt-1)
  ols.null.reg <- lm(Y ~ W.null-1)
  
  ols.alt <- ols.alt.reg$residuals
  ols.null <- ols.null.reg$residuals
  #  ols.alt <- Y - crossprod(P.alt,Y)
  #  ols.null <- Y - crossprod(P.null, Y)
  
  
  # Test Variances
  snd.index <- expand.grid(c(1:s),c(1:s))
  frth.indices <- expand.grid(c(1:s),c(1:s),c(1:s),c(1:s))
  
  #  CALCULATE MATRIX REPRESENTATION OF TEST STATS
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,s,x[1],x[2],MA.true)})
  Omega.tr.mat <- matrix(Omega.true,nrow=s,ncol=s)
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  
  Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.tr.target)
  
  # NORMED TEST VALUES
  Wald.tr.norm <- 1/Var.tr^(1/2)*Wald.ols.tr.mat
  
  return(c("Wald.tr.norm" = Wald.tr.norm))
}
