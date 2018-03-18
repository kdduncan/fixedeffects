OmegaCalc <- function(n,t,a,P.alt){
  
  # arZ is now the lagged projection matrix
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  aP.alt <- P.alt[,-seq1]-a*P.alt[,-seq2]
  
  # trying to edit the code to not need these anymore
  # / make more general
  pPZi <- solve(rep(1,t)%*%rep(1,t))%*%rep(1,t)
  PZi <- P(rep(1,t))
  
  # MA coefficients
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  # \phi_{t} matrix
  phiT <- toeplitz(MA[1:t])
  phiT[lower.tri(phiT)] <- 0
  
  # 2nd Error Correct
  # the correction is mean(arP^2)/(1+mid+th)
  # for each i, we know the part of P.alt is ((i-1)*t+1):((i-1)*t+t),((i-1)*t+1):((i-1)*t+t)
  # we can then construct projection matrices for each point
  snd.mid <- 0
  snd.thrd <- matrix(0,t,t)
  
  om2.one <- 0
  om2.two <-0
  sumPi2 <- 0
  
  om3.two <- 0
  om3.three <- 0
  om3.four <- 0
  sumPi1 <- 0
  for (i in 1:n){
    for(k in 1:(t-length(a))){
      snd.mid <- snd.mid+aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%phiT[k+length(a),]
      snd.thrd <- snd.thrd + aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%t(aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)])
      for(s in 1:t){
        om3.two <- om3.two+aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*identity(s > k)*MA[s-k]
        for(u in 1:t){
          om2.one <- om2.one + aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*(sum(MA[1:(length(MA)-abs(s-u))]*MA[(1+abs(s-u)):length(MA)])-identity(min(s,u)>k)*MA[s-k]*MA[u-k])
          
          om3.three <- om3.three + aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*identity(s > k)*identity(u > k)*MA[s-k]*MA[u-k]
          for(v in 1:t){
            om2.two.one <- identity(s > k)*MA[s-k]*sum(MA[1:(length(MA)-abs(u-v))]*MA[(1+abs(u-v)):length(MA)])
            om2.two.two <- identity(u > k)*MA[u-k]*sum(MA[1:(length(MA)-abs(s-v))]*MA[(1+abs(s-v)):length(MA)])
            om2.two.three <- identity(v > k)*MA[v-k]*sum(MA[1:(length(MA)-abs(u-s))]*MA[(1+abs(u-s)):length(MA)])
            om2.two <- om2.two+aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*(om2.two.one+om2.two.two+om2.two.three)
            
            om3.four <- om3.four + aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*identity(s > k)*identity(u > k)*identity(v > k)*MA[s-k]*MA[u-k]*MA[v-k]
            for(w in 1:t){
              sumPi1 <- sumPi1 +(FourthCrossMu(s,u,v,w,a)*aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+w),((i-1)*(t-1)+k)])
              sumPi2 <- sumPi2 + (FourthCrossSigma(s,v,u,w,a)
                                  *aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+w),((i-1)*(t-1)+k)])
            }
          }
        }
      }
    }
  }
  snd.mid <- -2/(n*(t-length(a)))*snd.mid
  snd.thrd <- 1/(n*(t-length(a)))*sum(diag(VarCov(t,a)%*%snd.thrd))
  
  # need omega1
  omega1 <- (1+snd.mid+snd.thrd)
  omega2 <- 1/(n*(t-length(a)))*(6*om2.one-4*om2.two+sumPi2)
  omega3 <- 1/(n*(t-length(a)))*(1-4*om3.two+6*om3.three-4*om3.four+sumPi1)
  
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  phiD <- c(1:(t-1))
  for(i in 1:(t-1)){
    sumphi0 <- c(1:t)
    sumphi <- c(1:t)
    for(k in 1:t){
      sumphi[k] <-  PZi[t,(1+abs(k-i))]*sum(MA[1:(length(MA)-(1+abs(k-i)))]*MA[(1+abs(k-i)):(length(MA)-1)], na.rm = TRUE)
    }
    phiD[i] <-  PZi[t,i]*sum(sumphi)
  }
  
  
  
  for (i in 1:dim(indices)[1]){
    sumPi1 <- sumPi1 +(FourthCrossMu(indices[i,1],indices[i,2],indices[i,3],indices[i,4],a)*(1-a)^4*PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
    sumPi2 <- sumPi2 + (FourthCrossSigma(indices[i,1],indices[i,2],indices[i,3],indices[i,4],a)*(1-a)^4*PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
  }
  
  omega2.og <- (1-4*(1-a)*PZi[t,t]+6*(1-a)^2*PZi[t,t]^2-4*(1-a)^3*PZi[t,t]^3+sumPi1)
  omega3.og <- (6*(1-a)^2*(PZi[t,t]^2*sum(MA[2:length(MA)]^2)+sum(phiD))
             -12*(1-a)^3*(PZi[t,t]^3*sum(MA[2:length(MA)]^2)+PZi[t,t]*sum(phiD))+sumPi2)
  
  return(c(omega1,omega2,omega3))
}