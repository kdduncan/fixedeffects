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
  return(data.frame(y,innov,arP))
}

Fourth <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  return((Frth/Snd^2-3)*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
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
  return(-3*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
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
  return(toeplitz(ARcovF(a, lag.max = t)))
}

ARcovF <- function (ar = numeric(), lag.max = r) {
  p <- length(ar)
  if (!p) 
    stop("empty model supplied")
  if (p > 0) {
    p1 <- p + 1L
    p2.1 <- p + p1
    A <- matrix(0, p1, p2.1)
    ind <- seq_len(p1)
    ind <- as.matrix(expand.grid(ind, ind))[, 2L:1L]
    ind[, 2] <- ind[, 1L] + ind[, 2L] - 1L
    A[ind] <- c(1, -ar)
    A[, 1L:p] <- A[, 1L:p] + A[, p2.1:(p + 2L)]
    rhs <- c(1, rep(0, p))
    ind <- p1:1
    Acf <- solve(A[ind, ind], rhs)
  }
  else Acf <- ar
  if (lag.max > p) {
    xx <- rep(0, lag.max-1-p)
    Acf <- c(Acf, filter(xx, ar, "recursive", init = rev(Acf)[1:p]))
  }
  Acf <- Acf[1L:lag.max]
  names(Acf) <- 0:(lag.max-1)
  
  Acf
}

# calculates \omega_{1}... \omega_{3} from the file momentmatching.tex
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

# bias corrected 2nd moments
SecondErrEstimation <- function(arP,omega1){
  
  
  # second moment error correction
  secondMerror <- (length(arP))^{-1}*sum(arP^2)
  
  unbiased2 <- secondMerror/omega1
  
  return(unbiased2)
}

# bias corrected 3rd moments
FourthErrEstimation <- function(arP,Snd,omega1,omega2,omega3){

  fourthMerror <- (length(arP))^{-1}*sum(arP^4)
  
  unbiased4 <- (fourthMerror-Snd^2*omega3)/omega2
  
  # fourth moment estimation time!
  return(unbiased4) 
}


StatVar <- function(dat,n,t,a,W.alt,W.null){
  # GLS var-cov matrix
  Om <- diag(n) %x% VarCov(t,a)
  C <-chol(solve(Om))
  
  nobs <- length(dat[,1])
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  e.alt  <- (C%*%dat[,1] - crossprod(P.alt,  C%*%dat[,1]))
  e.ols <- (dat[,1]-crossprod(P(W.alt),dat[,1]))
  sq.1 <- seq(t-1,n*t-1,t)
  sq.2 <- seq(t,n*t,t)
  arP <- e.ols[sq.2] - a*e.ols[sq.2]
  
  A.s <- P.null-d*P.alt-d
  
  omega <- OmegaCalc(n,a,VarCov(t,a))
  
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  K <- c(1:dim(indices)[1])

  
  Snd <- SecondErrEstimation(arP,omega[1])
  
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  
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
    K[i] <- Fourth(indices[i,1],indices[i,2],indices[i,3],indices[i,4],Snd,Frth,a)*sum(A.s[cbind(sq.1,sq.2)]*A.s[cbind(sq.3,sq.4)])
  }
  
  
  
  return(nrst^{-1}*sum(K)-nrst^{-1}*(diagSum+2*sum((diag(n) %x% matrix(1,nrow = t, ncol = t))*A.s^2))+2*(1+d))
}

fGLS <- function(dat,n,t,a,W.alt,W.null){
  # GLS var-cov matrix
  Om <- diag(n) %x% VarCov(t,a)
  C <-chol(solve(Om))
  
  nobs <- length(dat[,1])
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  e.null <- (C%*%dat[,1] - crossprod(P.null, C%*%dat[,1]))
  e.alt  <- (C%*%dat[,1] - crossprod(P.alt,  C%*%dat[,1]))
  
  
  fGLS.var <-  StatVar(dat,n,t,a,W.alt,W.null)
  
  return(sqrt(nrst/fGLS.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}

n <- 100
t <- 5
a <- 0
re <- rnorm
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
R <- diag(n)
dat <- data(n,t,a,re)

nsim <- 1000
dist <- c(1:nsim)
var <- c(1:nsim)
for(i in 1:nsim){
  dat <- data(n,t,a,re)
  dist[i] <- fGLS(dat,n,t,a,W.alt,W.null)
  var[i] <- StatVar(dat,n,t,a,W.alt,W.null)
}

a <- 0.5
dist2 <- c(1:nsim)
var2 <- c(1:nsim)
for(i in 1:nsim){
  dat <- data(n,t,a,re)
  dist2[i] <- fGLS(dat,n,t,a,W.alt,W.null)
  var2[i] <- StatVar(dat,n,t,a,W.alt,W.null)
}
