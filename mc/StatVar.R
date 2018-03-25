StatVar <- function(n,t,a,nrst,d,C,W.alt,P.alt,P.null, Snd, Frth){

  A.s <- P.null+d*P.alt-d
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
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
    
    K[i] <- 0
    # I think this is wrong? I think I'm missing the sums.
    for(j in 1:dim(indices)[1]){
      K[i] <- K[i]+(Fourth(indices[j,1],indices[j,2],indices[j,3],indices[j,4],Snd,Frth,a)*C[indices[i,1],indices[j,1]]*C[indices[i,2],indices[j,2]]*C[indices[i,3],indices[j,3]]*C[indices[i,4],indices[j,4]])*sum(A.s[cbind(sq.1,sq.2)]*A.s[cbind(sq.3,sq.4)])
    }
  }
  
  return(nrst^{-1}*sum(K)-nrst^{-1}*(diagSum+2*sum((diag(n) %x% matrix(1,nrow = t, ncol = t))*A.s^2))+2*(1+d))
}
