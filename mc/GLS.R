GLS <- function(dat,n,t,a,C,W.alt,W.null,P.alt,P.null){
  # GLS var-cov matrix

  
  nobs <- length(dat[,1])
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  Y.star <- C%*%dat[,1] 
  X.star.null <- crossprod(P.null, C%*%dat[,1])
  X.star.alt <- crossprod(P.alt,  C%*%dat[,1])
  
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  
  GLS.var <-  StatVarGLS(dat,n,t,a,W.alt,W.null)
  
  return(sqrt(nrst/GLS.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}