deltaG <- function(ar,t,Z){
  tmp <- matrix(0,length(ar),length(ar))
  
  Zk <- Z
  Zj <- Zk
  
  for(i in dim(tmp)[1]){
    for(j in dim(tmp)[2]){
      tmp[i,j] <- sum(-diag(toeplitz(ARcovFLag(ar,0,t))[1:t,1:(t-1)]%*%subProjectionLag(Z,Zk,t))
                      -diag(toeplitz(ARcovFLag(ar,0,t))[1:t,1:(t-1)]%*%subProjectionLag(Z,Zj,t))
                      +diag(toeplitz(ARcovFLag(ar,0,t))%*%subProjectionLast(Z,Zj,Zk,t)))
    }
  }
  
  return(1/(t-length(ar))*tmp)
}