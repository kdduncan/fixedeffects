################ REQUIRED FUNCTIONS################ 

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
FourthCrossSigma <- function(t,s,u,v,are){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  return(sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
         *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
         +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
         *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
         +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
         *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))])
         -3*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
               *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
               *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
               *MA[1:(length(MA)-abs(order[1]-order[4]))]))
}

# This function generates projection matrices
P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

################ Simulation Size ############
nsim <- 500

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
ar = .3
sd <- 1
re <- function(n) {
  rnorm(n,0,sd)
}

# Z
Z <- diag(n) %x% rep(1,t)
Zi <- rep(1,t)

PZ <- P(Z)
pPZi <- solve(Zi%*%Zi)%*%Zi
PZi <- P(Zi)


diffO <- matrix(0,nrow = nsim, ncol = t^2)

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

for(j in 1:nsim){
  #trying to make sure I can reconstruct the data/terms match my theory
  #ARdiff <- c()
  AREdiff <- c()
  ARE2diff <- c()
  ARE4diff <- c()
  midTerm <- matrix(0, nrow = n, ncol = t)
  finalTerm <- matrix(0,nrow = n, ncol = t^2)
  
  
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
    
    # making sure I have the right data structures in mind for evaluating expectaitons/limits
    #ARdiff <-c(ARdiff,yt[2:t]-ar*yt[1:(t-1)]-innovt[3:(t+1)])
    AREdiff <-c(AREdiff,errt[t]-ar*errt[(t-1)]-(innovt[(t+1)]-(1-ar)*PZi[1,]%*%yt[1:t]))
    ARE2diff <-c(ARE2diff,(errt[t]-ar*errt[(t-1)])^2-(innovt[(t+1)]^2-2*(1-ar)*PZi[1,]%*%yt[1:t]*innovt[(t+1)]
                                                    +(1-ar)^2*PZi[1,]%*%yt[1:t]%*%t(PZi[1,]%*%yt[1:t])))
    ARE4diff <- c(ARE4diff,(errt[t]-ar*errt[(t-1)])^4
                  -(innovt[(t+1)]^4
                  -4*(1-ar)*PZi[1,]%*%yt[1:t]*innovt[(t+1)]^3
                  +6*((1-ar)*PZi[1,]%*%yt[1:t])^2*innovt[(t+1)]^2
                  -4*((1-ar)*PZi[1,]%*%yt[1:t])^3*innovt[(t+1)]
                  +((1-ar)*PZi[1,]%*%yt[1:t])^4))

    # final time period "sample" errors    
    arP <- c(arP,errt[t]-ar*errt[(t-1)])
  }
  
  # differences between my "very large" estimator for Omega (OmegaTT) and the "large" estimator (OMega)
  Omega <- matrix(colMeans(finalTerm), nrow=t, ncol = t)/sd^2
  diffO[j,] <- as.vector(OmegaTT)-as.vector(Omega)
    

  # second moment error correction    
  true2Error <- (n*t)^{-1}*sum(innov*innov)
  secondMerror <- (n)^{-1}*sum(arP*arP)
  unbiased2 <- secondMerror/(1-2*(1-ar)*PZi[1,1]+(1-ar)^{2}*pPZi%*%OmegaTT%*%t(pPZi))
    
  # fourth moment error correction
  true4Error <- (n*t)^{-1}*sum(innov^4)
  fourthMerror <- (n)^{-1}*sum(arP^4)
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  phi0 <- 0
  phiD <- 0
  for (i in 1:t){
    phi0 <- phi0+ MA[1]*sum(MA[i:length(MA)], na.rm = TRUE)
    phiD <- phiD + sum(MA[1:(length(MA)-i)]*MA[i:(length(MA)-1)])
  }
  
  sumPi1 <- 0
  sumPi2 <- 0
  for (i in 1:dim(indices)[1]){
    sumPi1 <- sumPi1 +(FourthCrossMu(indices[i,1],indices[i,2],indices[i,3],indices[i,4],ar)
                  *PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
    sumPi2 <- sumPi2 + (FourthCrossSigma(indices[i,1],indices[i,2],indices[i,3],indices[i,4],ar)
                        *PZi[t,indices[i,1]]*PZi[t,indices[i,2]]*PZi[t,indices[i,3]]*PZi[t,indices[i,4]])
  }
  
  omega2 <- (1-4*(1-ar)*PZi[t,t]+6*(1-ar)^2*PZi[t,t]^2-4*(1-ar)*PZi[t,t]^3+(1-ar)^4*sumPi1)
  omega3 <- (6*(1-ar)^2*(PZi[t,t]*sum(MA[2:length(MA)]^2)+sum(PZi[t,1:(t-1)]*PZi[t,1:(t-1)]*phiD))
             -12*(1-ar)^2*PZi[t,t]*sum(PZi[t,1:(t-1)]*PZi[t,1:(t-1)]*phi0)+(1-ar)^4*sumPi2)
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

par(mfrow = c(3,1))
hist(AREdiff)
hist(ARE2diff)
hist(ARE4diff)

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
