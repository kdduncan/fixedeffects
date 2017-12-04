GLS <- function(dat,n,t,a,W.alt,W.null){
  # GLS var-cov matrix
  Om <- diag(n) %x% VarCov(t,a)
  C <-chol(solve(Om))
  
  nobs <- length(dat[,1])
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  e.null <- (C%*%dat[,1] - crossprod(P.null, C%*%dat[,1]))
  e.alt  <- (C%*%dat[,1] - crossprod(P.alt,  C%*%dat[,1]))
  
  
  GLS.var <-  StatVarGLS(dat,n,t,a,W.alt,W.null)
  
  return(sqrt(nrst/fGLS.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}