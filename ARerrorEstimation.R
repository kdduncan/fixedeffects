
genDat <- function(n,t,ar,re){
  # this function generates the data set. It should return a set of
  # y's, z's, and true errors.
  y <- c()
  for(i in 1:n){
    innov <- re(t)
    yt <- arima.sim(n = t,  list(ar = ar), innov = innov)
    y <- cbind(y,yt)
  }
  y <- as.vector(y)
  
  # Z
  Z <- diag(n) %x% rep(1,t)
  
  tmpReg <- lm(y ~ Z-1)
}

# now need to implement Hansen (2007) estimator....


# estimation of sample errors

dat <- genDat(100,5,.7,rnorm)

genARMoments <- function(){
  
}

P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

nsim <- 10
diff <- c(1:nsim)
diff4 <- c(1:nsim)

fourthDiff <- c(1:nsim)

for(k in 1:1){
  for(j in 1:nsim){
    
    # test code
    n <- 1000
    t <- 5
    ar = .7
    re <- rnorm
    
    y <- c()
    innov <- c()
    for(i in 1:n){
      innovt <- re(t)
      yt <- arima.sim(n = t,  list(ar = ar), innov = innovt)
      y <- cbind(y,yt)
      innov <- cbind(innov,innovt)
    }
    
    y <- as.vector(y)
    innov <- as.vector(innov)
    
    # Z
    Z <- diag(n) %x% rep(1,t)
    Zi <- rep(1,t)
    
    PZ <- P(Z)
    PZi <- P(Zi)
    
    tmpReg <- lm(y ~ Z-1)
    
    err <- y-P(Z)%*%y
    
    errM <- matrix(err, nrow = n, ncol = t)
    ARLead <- errM[1:n,(1+ceiling(length(ar)/t)):t]
    ARLag <- errM[1:n,1:(t-ceiling(length(ar)/t))]
    arP <- ARLead-ar*ARLag
    arP <- as.vector(t(arP))
    
    true2Error <- (n*t)^{-1}*sum(innov*innov)
    secondMerror <- (n*t)^{-1}*sum(arP*arP)
    unbiased2 <- secondMerror/(1-2*(1-ar)*PZi[1,1]+(1-2*ar+ar^2)*PZi[1,1])
    
    true4Error <- (n*t)^{-1}*sum(innov^4)
    fourthMerror <- (n*t)^{-1}*sum((arP)^4)
    
    w1 <- 6*(1-ar)^{2}*PZi[1,1]-(6*(1-ar)^{2}+12*(1-ar)^{3}-3*(1-ar)^{4})*PZi[1,1]^2+12*(1-ar)^{3}*PZi[1,1]^3-3*(1-ar)^{4}*t*PZi[1,1]^4
    w2 <- (1-4*(1-ar)*PZi[1,1]+6*(1-ar)^{2}*PZi[1,1]^2-4*(1-ar)^{3}*PZi[1,1]^{3}+(1-ar)^{4}*sum(PZi[1,]^{4}))
    
    unbiased4 <- (fourthMerror-unbiased2^2*w1)/w2
    
    diff[j] <- true2Error - unbiased2
    diff4[j] <- unbiased4 - 3
    
    
  }
  fourthDiff[k] <- mean(diff4)
}

hist(diff)
hist(diff4)

## fourth moment is still off  by roughly "1' when carrying out simulations
# thus I'm still probably messing up the math somewhere in carrying out expectations.
