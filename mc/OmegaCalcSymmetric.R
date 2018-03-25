# if P.alt is a L x L symmetric matrix across individuals
# we can improve run time significantly

OmegaCalcSymmetric <- function(n,t,a,P.alt){
  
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
  om2.three <- 0
  
  om3.two <- 0
  om3.three <- 0
  om3.four <- 0
  om3.five <- 0
  
  i = 1
  for(k in 1:(t-length(a))){
      snd.mid <- snd.mid+aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%phiT[k+length(a),]
      snd.thrd <- snd.thrd + aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%t(aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)])
      for(s in 1:t){
        om3.two <- sum(om3.two,ifelse(s >= k, aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*MA[1+s-(k+length(a))],0),na.rm=T)
        
        for(u in 1:t){
          om2.one <- om2.one + (aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]
                                *(sum(MA[1:(length(MA)-abs(s-u))]*MA[(1+abs(s-u)):length(MA)])-ifelse(min(s,u)>=k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))],0)))
          om3.three <- sum(om3.three,ifelse(s >= k+length(a) & u >= k+length(a),aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))],0),na.rm=T)
          for(v in 1:t){
            om2.two.one <- ifelse(s >= k+length(a),MA[1+s-(k+length(a))]*sum(MA[1:(length(MA)-abs(u-v))]*MA[(1+abs(u-v)):length(MA)]),0)-ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0)
            om2.two.two <- ifelse(u >= k+length(a),MA[1+u-(k+length(a))]*sum(MA[1:(length(MA)-abs(s-v))]*MA[(1+abs(s-v)):length(MA)]),0)-ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0)
            om2.two.three <- ifelse(v >= k+length(a),MA[1+v-(k+length(a))]*sum(MA[1:(length(MA)-abs(u-s))]*MA[(1+abs(u-s)):length(MA)]),0)-ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0)
            om2.two <- sum(om2.two,aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*(om2.two.one + om2.two.two+om2.two.three),na.rm=T)
            
            om3.four <- sum(om3.four,ifelse(s >= k+length(a) & u >= k+length(a) & v >= k+length(a),aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*MA[1+s-(k+length(a))]*MA[1+u-(k+length(a))]*MA[1+v-(k+length(a))],0),na.rm=T)
            for(w in 1:t){
              # currently I'm not summing these across n. This is PROBABLY the mistake.
              om3.five <- om3.five +(FourthCrossMu(s,u,v,w,a)*aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+w),((i-1)*(t-1)+k)])
              om2.three <- om2.three + (FourthCrossSigma(s,v,u,w,a)
                                        *aP.alt[((i-1)*t+s),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+u),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+v),((i-1)*(t-1)+k)]*aP.alt[((i-1)*t+w),((i-1)*(t-1)+k)])
            }
          }
        }
      }
    }
  
  
  # correction for second moment
  omega1 <- (1-2/(t-length(a))*snd.mid+1/(t-length(a))*sum(diag(VarCov(t,a)%*%snd.thrd)))
  
  omega2 <- 1/(t-length(a))*(6*om2.one-4*om2.two+om2.three)
  
  omega3 <- (1-1/(t-length(a))*4*om3.two+1/(t-length(a))*6*om3.three-1/(t-length(a))*4*om3.four+1/(t-length(a))*om3.five)
  
  return(c(omega1,omega2,omega3))
}