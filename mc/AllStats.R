
ols.noNorm <- function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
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
  
  # estimate the variance under the alt??
  #omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  #arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]
  
  #sigma.est.correction <- SecondErrEstimation(arP,omega[1])
  #mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
  sigma.est.null <- (n*t)/(n*t-1)*mean(ols.null^2)*(1-ar^2)
  mu.est.null <- (n*t)/(n*t-3)*Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  
  
  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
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

ols.stats <- function(n,t,a,Var.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp){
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
  
  # estimate the variance under the alt??
  #omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  #arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]
  
  #sigma.est.correction <- SecondErrEstimation(arP,omega[1])
  #mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  #frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  #Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  #Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)
  
  
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  
  #P.ar.we <- matrix(0,nrow=n*t,ncol=n*t)
  #P.gr.we <-  matrix(0,nrow=t,ncol=t)
  
  #Y.means <- matrix(0,nrow=t,ncol=t)
  P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
  P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)
  
  
  for(i in 1:dim(snd.index)[1]){
    diff <- abs(snd.index[i,1]-snd.index[i,2])
    
    tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
    tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
    tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
    
    #tmp.ar.mat <- matrix(0,nrow = n*t,ncol = n*t)
    #seq.1 <- seq(snd.index[i,1],n*t,by = t)
    #seq.2 <- seq(snd.index[i,2],n*t,by = t)
    #tmp.ar.mat[cbind(seq.1,seq.2)] <- (1/(n*t))*(1-ar^2)*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])
    
    #P.ar.we <- P.ar.we + tmp.ar.mat
    #P.gr.we[snd.index[i,1],snd.index[i,2]] <- t(ols.null)%*%Omega.gr.all[[i]]$P%*%ols.null
    #Y.means[snd.index[i,1],snd.index[i,2]] <- 1/n*sum(ols.null[seq.1]*ols.null[seq.2])
    
    P.ar.corr.we <-  P.ar.corr.we + (1/(n*t))*(diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
    
    P.gr.corr.we <- P.gr.corr.we+(1/n)*Omega.gr.all[[i]]$P*tmp.sum
    
  }
  P.gr.corr.we <- P.gr.corr.we
  P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)
  
  P.ar.corr.we <- P.ar.corr.we
  P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)
  
  #P.ar.fin <- t(diag(n*t)-P.null)%*%P.ar.we%*%(diag(n*t)-P.null)
  #P.gr.fin <- t(diag(n*t)-P.null)%*%(diag(n) %x% P.gr.we)%*%(diag(n*t)-P.null)
  
  #Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.tr.target))
  #Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  #Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.gr.target))
  
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  
  
  Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.tr.target)
  Wald.ols.ar.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.ar.corr.fin)/nrst)%*%Y)
  Wald.ols.gr.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.gr.corr.fin)/nrst)%*%Y)
  
  
  
  Var.gr <- nrst*varest(n,t,frth.indices,frth.true,Omega.true,((P.star-P.gr.corr.fin)/nrst))
  
  dat <- data.frame("i" = rep(1:n, each = t), "t" = rep(1:t,n),Y)
  
  Var.ar <- mean(unlist(replicate(100, own.boot.est.ar(dat,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp))))
  
  Wald.tr.norm <- 1/Var.tr^(1/2)*Wald.ols.tr.mat
  Wald.ar.norm <- 1/Var.ar^(1/2)*Wald.ols.ar.mat
  Wald.gr.norm <- 1/Var.gr^(1/2)*Wald.ols.gr.mat
  
  return(c("Wald.ols.tr" = Wald.ols.tr.mat,"Wald.ar.norm" = Wald.tr.norm,
           "Wald.ols.ar" = Wald.ols.ar.mat,"Wald.ar.norm" = Wald.ar.norm,
           "Wald.ols.gr" = Wald.ols.gr.mat,"Wald.gr.norm" = Wald.gr.norm))
  
}
