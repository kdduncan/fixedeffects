# This program tests the ability to estimate the second and fourth moments of the innovations
# for an AR(1) process using OLS residuals with persistent estimation error. It generalizes the
# procedure used in Calhoun (2011) to include covariance-stationary serial correlation that can be
# approximated by an AR(p) process

################ REQUIRED FUNCTIONS################ 
mcdesign <- expand.grid(n = c(500,1000,5000), # number of observations
                        t = c(2,5,10),
                        a= c(0.1,0.3,0.7),
                        e = c("rnorm","rt","re2"),
                        edf = c(5, 30), stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$t)

# centered exponential distribution
re2 <- function(n) {rexp(n)-1 }



domc <- function(mcdesign, nsim) {
  do.call(rbind, lapply(seq_along(mcdesign$t), function(i) {
    # now generate data set and 
    
    simavg <- colMeans(as.matrix(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      omega <- OmegaCalc(n,t,nsim,a,re)
      FourthErrEstimation(n,t,omega[1],omega[2],omega[3],a,re)
    }))))
    data.frame(mcdesign[i,], stat = "Fourth Moment Error", Mean.Error = simavg, row.names = seq_along(simavg))
  }))
}

# this term calculates the term \pi_{1,stuv} from the tex file momentmatching.tex
FourthCrossMu <- function(t,s,u,v,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  return(sum(MA[(1+abs(order[1]-order[4])):length(MA)]
             *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
             *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
             *MA[1:(length(MA)-abs(order[1]-order[4]))]))
}

# this function calculaties the term \pi_{2,stuv} from the tex file momentmatching.tex
FourthCrossSigma <- function(t,s,u,v,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  return(3*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
               *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
               *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
               *MA[1:(length(MA)-abs(order[1]-order[4]))])
         +(sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
           *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
           +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
           *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
           +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
           *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))])))
}

# This function generates projection matrices
P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

OmegaCalc <- function(n,t,nsim,a,re){
  
  pPZi <- solve(rep(1,t)%*%rep(1,t))%*%rep(1,t)
  PZi <- P(rep(1,t))
  
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  # for each sequence, generate OmegaTT and the omega's
  OmegaTT <- matrix(0,nrow = 10*nsim, ncol = t^2)
  sd <- matrix(0,nrow=10*nsim,ncol=1)
  for(j in 1:(10*nsim)){
    innovt <- re(t+1)
    yt <- if (a == 0) {
      innovt[2:(t+1)]
    } else{
      arima.sim(n = t+1,  list(ar = a), innov = innovt[2:(t+1)], n.start = 1, start.innov = innovt[1])[1:t]
    }
    OmegaTT[j,] <- as.vector(yt[1:t]%*%t(yt[1:t]))
    sd[j,] <- mean(innovt^2)
  }
  sd <- colMeans(sd)
  OmegaTT <- matrix(colMeans(OmegaTT), nrow=t, ncol = t)/sd^2
  
  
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

FourthErrEstimation <- function(n,t,omega1,omega2,omega3,a,re){
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  pPZi <- solve(rep(1,t)%*%rep(1,t))%*%rep(1,t)
  PZi <- P(rep(1,t))
  
  for(j in 1:nsim){
    
    # data
    y <- c()
    innov <- c()
    arP <- c()
    for(i in 1:n){
      innovt <- re(t+1)
      yt <- if (a == 0) {
        innovt[2:(t+1)]
      } else{
        arima.sim(n = t+1,  list(ar = a), innov = innovt[2:(t+1)], n.start = 1, start.innov = innovt[1])[1:t]
      }
      errt <- yt[1:t] - PZi%*%yt[1:t]
      y <- c(y,yt[1:t])
      innov <- c(innov,innovt[2:(t+1)])
      
      # final time period "sample" errors    
      arP <- c(arP,errt[t]-a*errt[(t-1)])
    }
    
    # second moment error correction
    secondMerror <- (n)^{-1}*sum(arP*arP)
    unbiased2 <- secondMerror/omega1
    
    # fourth moment error correction
    true4Error <- (n*t)^{-1}*sum(innov^4)
    fourthMerror <- (n)^{-1}*sum(arP^4)
    
    unbiased4 <- (fourthMerror-unbiased2^2*omega3)/omega2
    
    # fourth moment estimation time!
    return(unbiased4 - true4Error) 
  }
}


################ Simulation Size ############
nsim <- 1
sims <- domc(mcdesign,nsim)

################ Variables to Track ################ 

  # these variables track the mc distribution of my (un)biased second and fourth moment 
biased <- c(1:nsim)
unbiased <- c(1:nsim)
diff <- c(1:nsim)
diffUnbiased <- c(1:nsim)

biased4 <- c(1:nsim)
unbiased4D <- c(1:nsim)
diff4 <- c(1:nsim)
diff4Unbiased <- c(1:nsim)
diff4True <- c(1:nsim)

################ Generate Data Set ################ 




# test code
n <- 1000
t <- 5
ar <- 0.3
MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
sd <- 2
re <- function(n) {
  rnorm(n,0,sd)
}

pPZi <- solve(rep(1,t)%*%rep(1,t))%*%rep(1,t)
PZi <- P(rep(1,t))

OmegaTT <- matrix(0,nrow = n*nsim, ncol = t^2)

for(j in 1:(n*nsim)){
  innovt <- re(t+1)
  yt <- if (ar == 0) {
  innovt[2:(t+1)]
    } else{
      arima.sim(n = t+1,  list(ar = ar), innov = innovt[2:(t+1)], n.start = 1, start.innov = innovt[1])[1:t]
    }
  OmegaTT[j,] <- as.vector(yt[1:t]%*%t(yt[1:t]))
}
OmegaTT <- matrix(colMeans(OmegaTT), nrow=t, ncol = t)/sd^2

############Fourth Moment Error Correction Terms ############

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
  sumPi1 <- sumPi1 +(FourthCrossMu(indices[i,1],indices[i,2],indices[i,3],indices[i,4],ar)
                     *PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
  sumPi2 <- sumPi2 + (FourthCrossSigma(indices[i,1],indices[i,2],indices[i,3],indices[i,4],ar)
                      *PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
}

omega2 <- (1-4*(1-ar)*PZi[t,t]+6*(1-ar)^2*PZi[t,t]^2-4*(1-ar)^3*PZi[t,t]^3+(1-ar)^4*sumPi1)
omega3 <- (6*(1-ar)^2*(PZi[t,t]^2*sum(MA[2:length(MA)]^2)+sum(phiD))
           -12*(1-ar)^3*(PZi[t,t]^3*sum(MA[2:length(MA)]^2)+PZi[t,t]*sum(phiD))+(1-ar)^4*sumPi2)


for(j in 1:nsim){
  
  # data
  y <- c()
  innov <- c()
  arP <- c()
  for(i in 1:n){
    innovt <- re(t+1)
    yt <- if (ar == 0) {
      innovt[2:(t+1)]
    } else{
      arima.sim(n = t+1,  list(ar = ar), innov = innovt[2:(t+1)], n.start = 1, start.innov = innovt[1])[1:t]
    }
    errt <- yt[1:t] - PZi%*%yt[1:t]
    y <- c(y,yt[1:t])
    innov <- c(innov,innovt[2:(t+1)])

    # final time period "sample" errors    
    arP <- c(arP,errt[t]-ar*errt[(t-1)])
  }
  
  # second moment error correction    
  true2Error <- (n*t)^{-1}*sum(innov*innov)
  secondMerror <- (n)^{-1}*sum(arP*arP)
  unbiased2 <- secondMerror/(1-2*(1-ar)*PZi[1,1]+(1-ar)^{2}*pPZi%*%OmegaTT%*%t(pPZi))
    
  # fourth moment error correction
  true4Error <- (n*t)^{-1}*sum(innov^4)
  fourthMerror <- (n)^{-1}*sum(arP^4)

  

  unbiased4 <- (fourthMerror-unbiased2^2*omega3)/omega2
  
  # second moment comparison of biased vs bias corrected estimators
  biased[j] <- secondMerror
  unbiased[j] <- unbiased2
  diff[j] <- sd^2-secondMerror
  diffUnbiased[j] <- sd^2-unbiased2

  # fourth moment estimation time!
  biased4[j] <- fourthMerror
  unbiased4D[j] <- unbiased4
  diff4[j] <- fourthMerror -3*sd^4
  diff4Unbiased[j]  <- unbiased4 - 3*sd^4
  diff4True[j] <- (fourthMerror-omega3)/omega2
  }

par(mfrow = c(2,2))
hist(biased)
hist(unbiased)
hist(diff)
hist(diffUnbiased)

c(mean(diff), var(diff))
c(mean(diffUnbiased), var(diffUnbiased))

par( mfrow = c(2,2))
hist(biased4)
hist(unbiased4D)
hist(diff4)
hist(diff4Unbiased)

c(mean(diff4), var(diff4))
c(mean(diff4Unbiased), var(diff4Unbiased))
