set.seed(50014)
setwd("~/papers/fixedeffects_reset")

#detach("package:ggmap",unload = TRUE)

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

a.est <- function(Y,t,W.null,W.alt){
  n <- length(Y)/t
  ols <- lm(Y ~ W.alt-1)
  ARp <- data.frame(Lead = ols$residuals[-seq(1,(n*t-t+1),by = t)], Lag = ols$residuals[-seq(t,(n*t),by = t)])
  a.coef <- lm(ARp$Lead ~ ARp$Lag-1)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function(x) ExpValueAR.input(x), lower = -.99, upper = .99)
  return(tryCatch({as.numeric(expInverse(a.coef$coef[1]))},error=function(e){NA}))
}

a.fast.single <- function(sigmasq,t,s,u,MA){
  diff <- abs(s-u)
  
  return(sigmasq*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)]))
}

Fourth.Recover <- function(ols.null,Snd,ar,t,s,u,v){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  
  A <- (sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
        +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
        +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
        *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))]))
  B <- sum(MA[(1+abs(order[1]-order[4])):length(MA)]
           *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
           *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
           *MA[1:(length(MA)-abs(order[1]-order[4]))])
  mu <- mean(ols.null^4)/B+Snd^2*(3-A/B)
  return(mu)
}

Fourth.2 <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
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

snd.boot.ind <- function(x,t,s,u){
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
  
  return((length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))
}

ind.mse.pair <- function(x){
  return(x[1]*x[2])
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
  
  snd.su <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.u-Y.u))
  snd.vw <- (length(ids))^{-1}*sum((X.v-Y.v)*(X.w-Y.w))
  snd.sv <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.v-Y.v))
  snd.uw <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.w-Y.w))
  snd.sw <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.w-Y.w))
  snd.uv <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.v-Y.v))
  
  frth.pooled <- (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w)-2*(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv))
  
  return(frth.pooled)
}

DubSum <- function(n,t,s,u,v,w,P.star){
  sum <- 0
  for(i in 1:n){
    for(j in 1:n){
      ind1 <- t*(i-1)+s
      ind2 <- t*(j-1)+u
      ind3 <- t*(i-1)+v
      ind4 <- t*(j-1)+w
      
      sum <- sum+P.star[ind1,ind2]*P.star[ind3,ind4]
    }
  }
  
  sum
}

matDubSum <- function(n,t,s,u,v,w,P.star){
  
  seq1 <- seq(s,n*t,by=t)
  seq2 <- seq(u,n*t,by=t)
  seq3 <- seq(v,n*t,by=t)
  seq4 <- seq(w,n*t,by=t)
  
  sum(P.star[seq1,seq2]*P.star[seq3,seq4])
}

VarEst <- function(n,t,frth.indices,frth.true,Omega.true,P.star){
  
  Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
  
  sum <- 0
  for(i in 1:dim(frth.indices)[1]){
    s <-frth.indices[i,1]
    u <-frth.indices[i,2]
    v <-frth.indices[i,3]
    w <-frth.indices[i,4]
    
    seq1 <- seq(s,n*t,by = t)
    seq2 <- seq(u,n*t,by = t)
    seq3 <- seq(v,n*t,by = t)
    seq4 <- seq(w,n*t,by = t)
    
    mu.lead <- frth.true[i]*sum(P.star[seq1,seq2]*P.star[seq3,seq4])
    sigma.suvw.lead <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[seq1,seq2]*P.star[seq3,seq4])
    sigma.svwu.lead <- Omega.mat[s,v]*Omega.mat[w,u]*sum(P.star[seq1,seq3]*P.star[seq2,seq4])
    sigma.swuv.lead <- Omega.mat[s,w]*Omega.mat[u,v]*sum(P.star[seq1,seq4]*P.star[seq2,seq3])
    
    sigma.suvw <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[seq1,seq2])*sum(P.star[seq3,seq4])
    sigma.svwu <- Omega.mat[s,v]*Omega.mat[u,w]*DubSum(n,t,s,v,u,w,P.star)
    sigma.swuv <- Omega.mat[s,w]*Omega.mat[u,v]*DubSum(n,t,s,w,u,v,P.star)
    
    sum <- sum + mu.lead-sigma.suvw.lead-sigma.svwu.lead-sigma.swuv.lead+sigma.suvw+sigma.svwu+sigma.swuv
  }
  
  sum
}

matVarEst <- function(n,t,frth.indices,frth.true,Omega.true,P.star){
  
  Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
  
  sum <- 0
  for(i in 1:dim(frth.indices)[1]){
    s <-frth.indices[i,1]
    u <-frth.indices[i,2]
    v <-frth.indices[i,3]
    w <-frth.indices[i,4]
    
    seq1 <- seq(s,n*t,by = t)
    seq2 <- seq(u,n*t,by = t)
    seq3 <- seq(v,n*t,by = t)
    seq4 <- seq(w,n*t,by = t)
    
    mu.lead <- frth.true[i]*sum(P.star[seq1,seq2]*P.star[seq3,seq4])
    sigma.suvw.lead <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[seq1,seq2]*P.star[seq3,seq4])
    sigma.svwu.lead <- Omega.mat[s,v]*Omega.mat[w,u]*sum(P.star[seq1,seq3]*P.star[seq2,seq4])
    sigma.swuv.lead <- Omega.mat[s,w]*Omega.mat[u,v]*sum(P.star[seq1,seq4]*P.star[seq2,seq3])
    
    sigma.suvw <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[seq1,seq2])*sum(P.star[seq3,seq4])
    sigma.svwu <- Omega.mat[s,v]*Omega.mat[u,w]*matDubSum(n,t,s,v,u,w,P.star)
    sigma.swuv <- Omega.mat[s,w]*Omega.mat[u,v]*matDubSum(n,t,s,w,u,v,P.star)
    
    sum <- sum + mu.lead-sigma.suvw.lead-sigma.svwu.lead-sigma.swuv.lead+sigma.suvw+sigma.svwu+sigma.swuv
  }
  
  sum
}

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
  
  mat.k.1 <- matrix(0,nrow=n*t,ncol=n*t)
  mat.k.2 <- matrix(0,nrow=n*t,ncol=n*t)
  
  mat.k.1[cbind(t*(ids[,1]-1)+s,t*(ids[,2]-1)+u)] <- 1
  mat.k.2[cbind(t*(ids[,2]-1)+s,t*(ids[,1]-1)+u)] <- 1
  
  A <- matrix(0,nrow = n*t,ncol = n*t)
  seq.1 <- seq(s,n*t,by = t)
  seq.2 <- seq(u,n*t,by=t)
  A[cbind(seq.1,seq.2)] <- 1
  
  P.mid <- (A-(mat.k.1+mat.k.2))
  return(list("rslt" = (length(ids))^{-1}*t(x)%*%P.mid%*%x,"P" = P.mid)) 
}


## General Test Case

ols.stats <- function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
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
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)
  
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  #Sigma.ar <-  diag(n)%x% Omega.ar.mat
  #Sigma.gr <-  diag(n)%x% Omega.gr.mat
  
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  #mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  #mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))
  

  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))

  P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
  P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)
  for(i in 1:dim(snd.index)[1]){
    diff <- abs(snd.index[i,1]-snd.index[i,2])
    
    tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
    tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
    tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
    
    P.ar.corr.we <-  P.ar.corr.we + (diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
    
    P.gr.corr.we <- P.gr.corr.we+Omega.gr.all[[i]]$P*tmp.sum
  }
  P.gr.corr.we <- P.gr.corr.we
  P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)
  
  P.ar.corr.we <- P.ar.corr.we
  P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)
  
  # compute final test statistics
  #Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.tr.target)
  #Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.ar.target)
  #Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.gr.target)
  
  Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star)%*%Y/nrst-mean.tr.target)
  Wald.ols.ar.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.ar.corr.fin/(n*t))%*%Y/nrst
  Wald.ols.gr.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.gr.corr.fin/(n))%*%Y/nrst
  
  #Wald.ols.tr-Wald.ols.tr.mat
  #Wald.ols.ar-Wald.ols.ar.mat
  #Wald.ols.gr-Wald.ols.gr.mat
  
  tr.var <- n*matVarEst(n,t,frth.indices,frth.true,Omega.true,P.star)
  ar.var <- n*matVarEst(n,t,frth.indices,frth.ar,Omega.ar,(P.star-P.ar.corr.fin/(n*t)))
  gr.var <- n*matVarEst(n,t,frth.indices,frth.gr,Omega.gr,(P.star-P.gr.corr.fin/n))
  
  #tr.var.og <- n*VarEst(n,t,frth.indices,frth.true,Omega.true,P.star)
  #ar.var.og <- n*VarEst(n,t,frth.indices,frth.ar,Omega.ar,(P.star-P.ar.corr.fin/(n*t)))
  #gr.var.og <- n*VarEst(n,t,frth.indices,frth.gr,Omega.gr,(P.star-P.gr.corr.fin/n))
  # these are not the same!
  #tr.var-tr.var.og
  #ar.var-ar.var.og
  #gr.var-gr.var.og
  
  Wald.tr.norm <- 1/tr.var^(1/2)*Wald.ols.tr.mat
  Wald.ar.norm <- 1/ar.var^(1/2)*Wald.ols.ar.mat
  Wald.gr.norm <- 1/gr.var^(1/2)*Wald.ols.gr.mat
  
  return(c("Wald.ols.tr" = Wald.ols.tr.mat,"Wald.ols.ar" = Wald.ols.ar.mat,"Wald.ols.gr" = Wald.ols.gr.mat,
           "Wald.tr.norm" = Wald.tr.norm,"Wald.ar.norm" = Wald.ar.norm,"Wald.gr.norm" = Wald.gr.norm))
  
}

ols.stats.nonorm <-function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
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
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  #frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
  P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)
  for(i in 1:dim(snd.index)[1]){
    diff <- abs(snd.index[i,1]-snd.index[i,2])
    
    tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
    tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
    tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
    
    P.ar.corr.we <-  P.ar.corr.we + (diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
    
    P.gr.corr.we <- P.gr.corr.we+Omega.gr.all[[i]]$P*tmp.sum
  }
  P.gr.corr.we <- P.gr.corr.we
  P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)
  
  P.ar.corr.we <- P.ar.corr.we
  P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)
  
  # compute final test statistics
  #Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.tr.target)
  #Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.ar.target)
  #Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.gr.target)

  Wald.ols.ar.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.ar.corr.fin/(n*t))%*%Y/nrst
  Wald.ols.gr.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.gr.corr.fin/(n))%*%Y/nrst
  
  
  return(c("Wald.ols.ar" = Wald.ols.ar.mat,"Wald.ols.gr" = Wald.ols.gr.mat))
}
 

ols.stats.2 <-function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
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
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  #frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
  P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)
  for(i in 1:dim(snd.index)[1]){
    diff <- abs(snd.index[i,1]-snd.index[i,2])
    
    tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
    tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
    tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
    
    P.ar.corr.we <-  P.ar.corr.we + (diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
    
    P.gr.corr.we <- P.gr.corr.we+Omega.gr.all[[i]]$P*tmp.sum
  }
  P.gr.corr.we <- P.gr.corr.we
  P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)
  
  P.ar.corr.we <- P.ar.corr.we
  P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)
  
  # compute final test statistics
  #Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.tr.target)
  #Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.ar.target)
  #Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))-mean.gr.target)
  
  Wald.ols.ar.mat <- nrst^(1/2)*t(Y)%*%(P.ar.corr.fin/(n*t))%*%Y/nrst
  Wald.ols.gr.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.gr.corr.fin/(n))%*%Y/nrst
  
  ar.var <- nrst*matVarEst(n,t,frth.indices,frth.ar,Omega.ar,(P.star-P.ar.corr.fin/(n*t))/nrst)
  gr.var <- nrst*matVarEst(n,t,frth.indices,frth.gr,Omega.gr,(P.star-P.gr.corr.fin/(n))/nrst)
  
  Wald.ols.ar.norm <- 1/ar.var^(1/2)*Wald.ols.ar.mat
  Wald.ols.gr.norm <- 1/gr.var^(1/2)*Wald.ols.gr.mat
  
  return(c("Wald.ols.ar" = Wald.ols.ar.mat,"Wald.ols.gr" = Wald.ols.gr.mat,"Wald.ar.norm"=Wald.ols.ar.norm,"Wald.gr.norm"= Wald.ols.gr.norm))
}

nsim <- 200

n <- 500
t <- 3
a <- 0.5
#re <- rnorm
re <- function(n){rt(n,8)}

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt-P.null

#ols.mc <- as.data.frame(t(replicate(nsim,ols.stats(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re))))

#ols.mc.nonorm <- as.data.frame(t(replicate(nsim,ols.stats.nonorm(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re))))
ols.mc.2 <- as.data.frame(t(replicate(nsim,ols.stats.2(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re))))

var(ols.mc.2$Wald.ols.gr)
var(ols.mc.2$Wald.gr.norm)

par(mfrow=c(1,2))
hist(ols.mc$Wald.ols.tr)
hist(ols.mc$Wald.tr.norm)

hist(ols.mc$Wald.ols.ar)
hist(ols.mc$Wald.ar.norm)

hist(ols.mc$Wald.ols.gr)
hist(ols.mc$Wald.gr.norm)
dev.off()

#var(ols.mc$Wald.tr.norm)
#var(ols.mc$Wald.ar.norm)
#var(ols.mc$Wald.gr.norm)


#################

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
frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})

# fourth moments group
frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))

Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)


mean.tr.target <- sum(diag((diag(n)%x% Omega.tr.mat)%*%P.star)/nrst)
mean.ar.target <- sum(diag((diag(n)%x% Omega.ar.mat)%*%P.star)/nrst)
mean.gr.target <- sum(diag((diag(n)%x% Omega.gr.mat)%*%P.star)/nrst)


MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))

P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)
for(i in 1:dim(snd.index)[1]){
  diff <- abs(snd.index[i,1]-snd.index[i,2])
  
  tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
  tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
  tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
  
  P.ar.corr.we <-  P.ar.corr.we + (diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
  
  P.gr.corr.we <- P.gr.corr.we+Omega.gr.all[[i]]$P*tmp.sum
}
P.gr.corr.we <- P.gr.corr.we
P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)

P.ar.corr.we <- P.ar.corr.we
P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)

# compute final test statistics
Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/nrst))-mean.tr.target)
Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/nrst))-mean.ar.target)
Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/nrst))-mean.gr.target)

Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star)%*%Y/nrst-mean.tr.target)
Wald.ols.ar.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.ar.corr.fin/(n*t))%*%Y/nrst
Wald.ols.gr.mat <- nrst^(1/2)*t(Y)%*%(P.star-P.gr.corr.fin/(n))%*%Y/nrst

Wald.ols.tr-Wald.ols.tr.mat
Wald.ols.ar-Wald.ols.ar.mat
Wald.ols.gr-Wald.ols.gr.mat

tr.var <- nrst*matVarEst(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)
ar.var <- nrst*matVarEst(n,t,frth.indices,frth.true,Omega.true,(P.star/nrst-P.ar.corr.fin/(nrst*n*t)))
gr.var <- nrst*matVarEst(n,t,frth.indices,frth.true,Omega.true,(P.star-P.gr.corr.fin/(n))/nrst)
# why is this working here but not at home??

gr.var

#tr.var.og <- nrst*VarEst(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)
#ar.var.og <- nrst*VarEst(n,t,frth.indices,frth.ar,Omega.ar,(P.star-P.ar.corr.fin/(n*t))/nrst)
#gr.var.og <- nrst*VarEst(n,t,frth.indices,frth.gr,Omega.gr,(P.star-P.gr.corr.fin/(n))/nrst)

# some of the error might be coming from higher moments estimation error?
#mean(frth.true-frth.ar)
#mean(frth.true-frth.gr)
#mean(Omega.true-Omega.ar)
#mean(Omega.true-Omega.gr)


#tr.var-tr.var.og
#ar.var-ar.var.og
#gr.var-gr.var.og

val <- 1:dim(frth.indices)[1]
for(i in 1:dim(frth.indices)[1]){
  val[i] <- DubSum(n,t,frth.indices[i,1],frth.indices[i,2],frth.indices[i,3],frth.indices[i,4],(P.star-P.ar.corr.fin/(n*t))/nrst)-matDubSum(n,t,frth.indices[i,1],frth.indices[i,2],frth.indices[i,3],frth.indices[i,4],(P.star-P.ar.corr.fin/(n*t))/nrst)
}
sum(val)

