StatVarGLS <- function(dat,n,t,a,W.alt,W.null){
  # GLS var-cov matrix
  Om <- diag(n) %x% VarCov(t,a)
  C <-chol(solve(Om))
  
  nobs <- length(dat[,1])
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  e.alt  <- (C%*%dat[,1] - crossprod(P.alt,  C%*%dat[,1]))
  e.ols <- (dat[,1]-crossprod(P(W.alt),dat[,1]))
  sq.1 <- seq(t-1,n*t-1,t)
  sq.2 <- seq(t,n*t,t)
  arP <- e.ols[sq.2] - a*e.ols[sq.1]
  
  A.s <- P.null-d*P.alt-d
  
  omega <- OmegaCalc(n,a,VarCov(t,a))
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  FourthMoments <- c(1:dim(indices)[1])
  K <- c(1:dim(indices)[1])
  
  sndM <- expand.grid(c(1:t),c(1:t))
  diagSum <- 0
  for(i in 1:dim(sndM)[1]){
    diagSum <- diagSum+ A.s[sndM[i,1],sndM[i,1]]*A.s[sndM[i,2],sndM[i,2]]
  }
  diagSum <- n*diagSum
  
  for(i in 1:dim(indices)[1]){
    sq.1 <- seq(indices[i,1],(n-1)*t+indices[i,1], by = t)
    sq.2 <- seq(indices[i,2],(n-1)*t+indices[i,2], by = t)
    sq.3 <- seq(indices[i,3],(n-1)*t+indices[i,3], by = t)
    sq.4 <- seq(indices[i,4],(n-1)*t+indices[i,4], by = t)
    
    A.ts <- A.s[c(sq.1,sq.2)]
    A.uv <- A.s[c(sq.3,sq.4)]
    FourthMoments[i] <- Fourth(indices[i,1],indices[i,2],indices[i,3],indices[i,4],1,3,a)*sum(A.s[cbind(sq.1,sq.2)]*A.s[cbind(sq.3,sq.4)])
  }
  
  for(i in 1:dim(indices)[1]){
    K[i] <- 0
    for(j in 1:dim(indices)[1]){
      K[i] <- K[i]+(FourthMoments[j]*C[indices[i,1],indices[j,1]]*C[indices[i,2],indices[j,2]]*C[indices[i,3],indices[j,3]]*C[indices[i,4],indices[j,4]])
    }
  }
  
  return(nrst^{-1}*sum(K)-nrst^{-1}*(diagSum+2*sum((diag(n) %x% matrix(1,nrow = t, ncol = t))*A.s^2))+2*(1+d))
}