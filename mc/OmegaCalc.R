OmegaCalc <- function(n,a,OmegaTT){
  
  pPZi <- solve(rep(1,t)%*%rep(1,t))%*%rep(1,t)
  PZi <- P(rep(1,t))
  
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  phiD <- c(1:(t-1))
  for(i in 1:(t-1)){
    sumphi0 <- c(1:t)
    sumphi <- c(1:t)
    for(k in 1:t){
      sumphi[k] <-  sum(MA[1:(length(MA)-(1+abs(k-i)))]*MA[(1+abs(k-i)):(length(MA)-1)], na.rm = TRUE)*PZi[t,(1+abs(k-i))]
    }
    phiD[i] <-  PZi[t,i]*sum(sumphi)
  }
  
  
  sumPi1 <- 0
  sumPi2 <- 0
  for (i in 1:dim(indices)[1]){
    sumPi1 <- sumPi1 +(FourthCrossMu(indices[i,1],indices[i,2],indices[i,3],indices[i,4],a)
                       *PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
    sumPi2 <- sumPi2 + (FourthCrossSigma(indices[i,1],indices[i,2],indices[i,3],indices[i,4],a)
                        *PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
  }
  
  omega1 <- (1-2*(1-a)*PZi[1,1]+(1-a)^{2}*pPZi%*%OmegaTT%*%t(pPZi))
  omega2 <- (1-4*(1-a)*PZi[t,t]+6*(1-a)^2*PZi[t,t]^2-4*(1-a)^3*PZi[t,t]^3+(1-a)^4*sumPi1)
  omega3 <- (6*(1-a)^2*(PZi[t,t]^2*sum(MA[2:length(MA)]^2)+sum(phiD))
             -12*(1-a)^3*(PZi[t,t]^3*sum(MA[2:length(MA)]^2)+PZi[t,t]*sum(phiD))+(1-a)^4*sumPi2)
  
  return(c(omega1,omega2,omega3))
}