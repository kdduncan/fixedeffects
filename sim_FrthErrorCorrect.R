
# number simulations for each proposed AR(1) process
nsim <- 1000

n = 1000 # number of individuals
t = 3 # number of time periods we observe each individual
a <- c(.5) # proposed set of AR(1) coefficients to do the bias correction on
re <- rnorm # innovations 

W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix


diff.total <- c(1:nsim)

for(j in 1:length(a)){
  for(i in 1:nsim){
    dat <- dataGen(n,t,a[j],re)
    err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
    sq.1 <- seq(t-1,n*t-1,t)
    sq.2 <- seq(t,n*t,t)
    arP <- err.ols[sq.2] - a[j]*err.ols[sq.1]
    CrossProd <- crossprod(P.alt,dat[,1])[sq.2]
    #arP.est <- arP-(dat[sq.2,2]-(1-a[j])*CrossProd)
    # Last time I ran it, yes, up to (-4e^-16,4e^16) for about all a.
    
    omega <- OmegaCalc(n,a,VarCov(t,a))
    
    #indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
    #K <- c(1:dim(indices)[1])
    
    Snd <- SecondErrEstimation(arP,omega[1])
    
    Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
    diff.total[i] <- (3-Frth)
  }
}

#
jpeg("fourthMomentsfix.jpg")
hist(diff.total[1:850], main = "nsim = 850, n = 1000, a = 0.5, t = 3\n Fourth Moment")
dev.off()
