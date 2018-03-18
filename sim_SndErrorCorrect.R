# This program follows the results of Lemma 2.1 to estimate the second moments of a variety of
# AR(1) processes and judge the efficiency of the proof.  

setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


# number simulations for each proposed AR(1) process
nsim <- 500

# Data generation
n = 500 # number of individuals
t = 5 # number of time periods we observe each individual
a <- .5 # proposed set of AR(1) coefficients to do the bias correction on
re <- rnorm # innovations 

# these three vectors just track the empirically true bias correction
# that recovers the innovation process' second moments
# ideally my bias correction should be equal to the mean(first.term+second.term+third.term)
first.term <- c(1:nsim)
second.term <- c(1:nsim)
third.term <- c(1:nsim)
est.term <- c(1:nsim)

# design matrix is that the intercept changes for every
# individual
W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix
seq1 <- seq(1,(n*t-t+1),by = t)
seq2<- seq(t,(n*t),by = t)
aP.alt <- P.alt[,-seq1] - a*P.alt[,-seq2]
MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))

phiT <- toeplitz(MA[1:t])
phiT[lower.tri(phiT)] <- 0

# 2nd Error Correct
# for each i, we know the part of P.alt is ((i-1)*t+1):((i-1)*t+t),((i-1)*t+1):((i-1)*t+t)
# we can then construct projection matrices for each point
mid <- 0
for (i in 1:n){
  for(k in 1:(t-length(a))){
    mid <- mid +aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%phiT[k+length(a),]
  }
}
mid <- -2/(n*(t-length(a)))*mid

thrd <- matrix(0,t,t)
for (i in 1:n){
  for(k in 1:(t-length(a))){
    thrd <- thrd + aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)]%*%t(aP.alt[((i-1)*t+1):((i-1)*t+t),((i-1)*(t-1)+k)])
  }
}
thrd <- 1/(n*(t-length(a)))*sum(diag(VarCov(t,a)%*%thrd))
# currently off by something like +/- 1e^{-4}. Very accurate!


for(i in 1:nsim){
    # draw a sample. This function already assumes W.alt, and in the future need to
    # improve it to include W.null and beta.null for more general research designs
    dat <- dataGen(n,t,a,re)
    # calculate OLS errors
    #View(crossprod(P.alt,dat[,1])) is the same for each t-block as required.
    err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
    
    # Following Lemma 2.1 we only care about t = T, and since its an AR(1) process
    # the terms in t-1. So we construct our OLS residual based AR(1) sample.
    arP <- err.ols[-seq1] - a*err.ols[-seq2]
    
    # next we show that this ols based estimate agrees with equation (8)
    CrossProd <- crossprod(P.alt,dat[,1])[-seq1]

    #Calculate sample "in sample" perfect correction
    first.term[i] <- mean(dat[-seq1,2]^2)
    second.term[i] <- mean(-2*(1-a)*CrossProd*dat[-seq1,2])
    third.term[i] <- (1-a)^2*mean(CrossProd^2)
    est.term[i] <- mean(arP^{2})/(1+mid+thrd)
}

hist(1-first.term)
hist(c(mid) - second.term)
hist(c(thrd) - third.term)


jpeg('a5sndCorrect.jpg')
hist(as.vector(1-2*(1-a)*P.alt[1,1]+(1-a)^{2}*P.alt[1,1:t]%*%VarCov(t,a)%*%as.vector(P.alt[1:t,1]))-(first.term+second.term+third.term), xlab = "diff", main = "AR = 0.5, nsim = 500, n = 1000;\n Differences between finite sample and asymptotic theory")
dev.off()
