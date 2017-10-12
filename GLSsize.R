# Generates projection matrices
P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

#create dataset
data <- function(n,t,a,re){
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
    errt <- yt[1:t] - P(rep(1,t))%*%yt[1:t]
    y <- c(y,yt[1:t])
    innov <- c(innov,innovt[2:(t+1)])
    
    # final time period "sample" errors    
    arP <- c(arP,errt[t]-a*errt[(t-1)])
  }
  return(cbind(y,innov,arP))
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

# generates the VarCov matrix for the AR(p) process
VarCov <- function(t,a){
  return(toeplitz(ARMAacf(a, lag.max = t-1)))
}

# calculates \omega_{1}... \omega_{3} from the file momentmatching.tex
OmegaCalc <- function(n,t,a,OmegaTT){
  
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

# bias corrected 2nd moments
SecondErrEstimation <- function(dat,omega1){
    # second moment error correction
    secondMerror <- (n)^{-1}*sum(dat[,3]*dat[,3])
    
    unbiased2 <- secondMerror/omega1
    
    return(unbiased2)
}

# bias corrected 3rd moments
FourthErrEstimation <- function(dat,Scnd,omega1,omega2,omega3){
  
    fourthMerror <- (n)^{-1}*sum(dat[,3]^4)
    
    unbiased4 <- (fourthMerror-Scnd^2*omega3)/omega2
    
    # fourth moment estimation time!
    return(unbiased4) 
}


StatVar <- function(dat,n,t,a,W,R){
  Om <- diag(n) %x% VarCov(t,a)
  Var <- solve(t(W)%*%solve(Om)%*%W)
  q <- dim(R)[1]
  invOm <- solve(Om)
  C <-solve(chol(Om))
  
  A <- t(C)%*%W%*%solve(t(W)%*%solve(Om)%*%W)%*%t(R)%*%solve(R%*%solve(t(W)%*%solve(Om)%*%W)%*%t(R))%*%R%*%solve(t(W)%*%solve(Om)%*%W)%*%t(W)%*%C
  B <- diag(n*t)-t(C)%*%W%*%solve(t(W)%*%solve(Om)%*%W)%*%t(W)%*%C
  d <- dim(R)[1]/(n*(t-1))
  A.s <- A-d*B
  
  omega <- OmegaCalc(n,t,a,VarCov(t,a))
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  K <- c(1:dim(indices)[1])
  
  for(i in 1:dim(indices)[1]){
    sq.1 <- seq(indices[i,1],(n-1)*t+indices[i,1], by = t)
    sq.2 <- seq(indices[i,2],(n-1)*t+indices[i,2], by = t)
    sq.3 <- seq(indices[i,3],(n-1)*t+indices[i,3], by = t)
    sq.4 <- seq(indices[i,4],(n-1)*t+indices[i,4], by = t)
    
    Snd <- SecondErrEstimation(dat,omega[1])
    K[i] <- (FourthErrEstimation(dat,Snd,omega[1],omega[2],omega[3])*FourthCrossMu(indices[i,1],indices[i,2],indices[i,3],indices[i,4],a)
      +Snd^2*FourthCrossSigma(indices[i,1],indices[i,2],indices[i,3],indices[i,4],a))*sum(diag(A.s[sq.1,sq.2])*diag(A.s[sq.3,sq.4]))
  }
  
  return(q^{-1}*sum(K)-3*q^{-1}*sum(diag(A.s))+2*(1+d))
}

fGLS <- function(dat,n,t,a,W.alt,W.null,R){
  # GLS var-cov matrix
  Om <- diag(n) %x% VarCov(t,a)
  C <-solve(chol(Om))
  
  # GLS estimation
  x.alt <- lm(C%*%dat[,1] ~ C%*%W.alt-1)
  x.null <- lm(C%*%dat[,1] ~ C%*%W.null-1)
  
  # Test Statistic
  num <- (x.null$coef - x.alt$coef%*%R)%*%solve(t(W.alt)%*%solve(Om)%*%W.alt)%*%t(x.null$coef - x.alt$coef%*%R)/dim(R)[1]
  den <- t((dat[,1]-W.alt%*%x.alt$coefficients))%*%Om%*%(dat[,1]-W.alt%*%x.alt$coefficients)/(n*(t-1))
  
  fGLS.var <-  StatVar(dat,n,t,a,W.alt,R)
  
  return((num/den-1))
}

n <- 600
t <- 5
a <- 0.5
re <- rnorm
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
R <- diag(n)
dat <- data(n,t,a,re)

nsim <- 500
dist <- c(1:nsim)
for(i in 1:nsim){
  dat <- data(n,t,a,re)
  dist[i] <- StatVar(dat,n,t,a,W,R)
}



nsim <- 1
dist <- c(1:nsim)
for(i in 1:nsim){
  dat <- data(n,t,a,re)
  dist[i] <-fGLS(dat,n,t,a,W.alt,W.null,R)
}
