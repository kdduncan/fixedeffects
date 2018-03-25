setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

# number simulations for each proposed AR(1) process
nsim <- 200

n <- 750
t <- 5
a <- 0.5
W.null <- matrix(1,nrow = n*t, ncol = 1)
re <- rnorm # innovations 

W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix
seq1 <- seq(1,(n*t-t+1),by = t)
seq2<- seq(t,(n*t),by = t)
aP.alt <- P.alt[,-seq1] - a*P.alt[,-seq2]
MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))

phiT <- toeplitz(MA[1:t])
phiT[lower.tri(phiT)] <- 0

snd.mid <- 0
snd.thrd <- matrix(0,t,t)

om2.one <- 0
om2.two <-0
om2.three <- 0

om3.two <- 0
om3.three <- 0
om3.four <- 0
om3.five <- 0

for(k in 1:(t-length(a))){
  for (i in 1:n){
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
}

### CURRENTLY CALCULATING FOR  K = 4.

# correction for second moment
omega1 <- (1-2/(n*(t-length(a)))*snd.mid+1/(n*(t-length(a)))*sum(diag(VarCov(t,a)%*%snd.thrd)))

# correction for fourth moment
omega2 <- 1/(n*(t-length(a)))*(6*om2.one-4*om2.two+om2.three)

# 6*(1-a)^2*(PZi[t,t]^2*sum(MA[2:length(MA)]^2)+sum(phiD)) = 7.55 != 1/n*6*om2.one = 0.83
# 12*(1-a)^3*(PZi[t,t]^3*sum(MA[2:length(MA)]^2)+PZi[t,t]*sum(phiD)) = 0.151 != 1/n*4*om2.two = 0.178
# om2.three/n = sumPi2 = 0.05315865
omega3 <- (1-1/(n*(t-length(a)))*4*om3.two+1/(n*(t-length(a)))*6*om3.three-1/(n*(t-length(a)))*4*om3.four+1/(n*(t-length(a)))*om3.five)
# none of these no longer line up
# 1/(n)*4*om3.two =4*(1-a)*PZi[t,t] = 0.4 =  0.4
# 1/(n)*6*om3.three = 0.06 = 6*(1-a)^2*PZi[t,t]^2 = 0.06
# 1/n*4*om3.four = 0.004 = 4*(1-a)^3*PZi[t,t]^3 = 0.04
# 1/n*om3.five = sumPi1

snd.est.term <- c(1:nsim)
frth.est.term <- c(1:nsim)

P.sym <- P(rep(1,t))
omega.sym <- OmegaCalcSymmetric(n,t,a,P.sym)

for(i in 1:nsim){
    dat <- dataGen(n,t,a,re)
    err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
    arP <- err.ols[-seq1] - a*err.ols[-seq2]
    #k = 4
    #arP <- arP[seq(4,n*(t-1),by = 4)]
    
    snd.est.term[i] <- mean(arP^{2})/omega1
    frth.est.term[i] <- (mean(arP^{4})-snd.est.term[i]*omega2)/omega3
}

hist(snd.est.term)
mean(snd.est.term)
hist(frth.est.term)
mean(frth.est.term)
plot(density(snd.est.term))
# with k = 4; 0.9990001
# 1.000275
# 1.000329
plot(density(frth.est.term))
# with k= 4, 3.008112
# 3.078671
# 3.095493
# so seems to be overcorrecting.
#missed <- (frth.est.term-3*omega3)/snd.est.term
#mean(missed)

#
jpeg("fourthMomentsfix.jpg")
plot(density(frth.est.term), main = "Fourth Moment Error Correction", sub = "Corrected")
lines(density(frth.est.term.4))
#hist(diff.total, main = "nsim = 850, n = 1000, a = 0.5, t = 3\n Fourth Moment")
dev.off()
