# This program follows the results of Lemma 2.1 to estimate the second moments of a variety of
# AR(1) processes and judge the efficiency of the proof.  

setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


# number simulations for each proposed AR(1) process
nsim <- 500

# Data generation
n = 1000 # number of individuals
t = 5 # number of time periods we observe each individual
a <- c(.5) # proposed set of AR(1) coefficients to do the bias correction on
re <- rnorm # innovations 

# these three vectors just track the empirically true bias correction
# that recovers the innovation process' second moments
# ideally my bias correction should be equal to the mean(first.term+second.term+third.term)
first.term <- c(1:nsim)
second.term <- c(1:nsim)
third.term <- c(1:nsim)

# design matrix is that the intercept changes for every
# individual
W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix

# the function Varcov(t,a) generates a t x t Variance-Covariance matrix for
# and AR(1) process with rho = a.

#From our design matrix, and by Lemma 2.1 the bias amounts of taking a usual LLN for the OLS residuals squared
# and dividing by 
# (1-2*(1-a)*P.alt[1,1]+(1-a[j])^{2}*P.alt[1,1:t]%*%VarCov(t,a[j])%*%t(as.vector(P.alt[1,1:t])))
diff3 <- c(1:length(a)) #tracks the difference between -2*(1-a)*P.alt[1,1] and the mean 
                        # empirical bias correction that recovers the true parameter
diff2 <- c(1:length(a)) #tracks the difference between (1-a[j])^{2}*P.alt[1,1:t]%*%VarCov(t,a[j])%*%t(as.vector(P.alt[1,1:t]))
                        # and the mean empirical bias correction that recovers the true parameter
diff1 <- c(1:length(a))

diff.total <- c(1:length(a))
# index over all AR parameters
for(j in 1:length(a)){
  # for each AR parameter, draw a number of simulations
  # Each simulation calculates an exact population-level fit that would
  # recover the true bias correction and ensures claims made in Lemma 2.1 are correct
  for(i in 1:nsim){
    # draw a sample. This function already assumes W.alt, and in the future need to
    # improve it to include W.null and beta.null for more general research designs
    dat <- dataGen(n,t,a[j],re)
    # calculate OLS errors
    #View(crossprod(P.alt,dat[,1])) is the same for each t-block as required.
    err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
    
    # Following Lemma 2.1 we only care about t = T, and since its an AR(1) process
    # the terms in t-1. So we construct our OLS residual based AR(1) sample.
    sq.1 <- seq(t-1,n*t-1,t)
    sq.2 <- seq(t,n*t,t)
    arP <- err.ols[sq.2] - a[j]*err.ols[sq.1]
    
    #arP.true <- dat[sq.2,1]-a[j]*dat[sq.1,1]
    #arP.true.est <- arP.true - dat[sq.2,2]
    # next we show that this ols based estimate agrees with equation (8)
    CrossProd <- crossprod(P.alt,dat[,1])[sq.2]
    arP.est <- arP-(dat[sq.2,2]-(1-a[j])*CrossProd)
    # Last time I ran it, yes, up to (-4e^-16,4e^16) for about all a.
    
    # Repeat for arP^2/equation (8) squared
    #arP2.est <- arP^2-(dat[sq.2,2]^2-2*(1-a[j])*CrossProd*dat[sq.2,2]+(1-a[j])^2*CrossProd^2)
    # this one is slightly less accurate, at only (-2e^-15,2e^-15)
    # but still relatively accurate up to "floating point error"
    
    # next we construct the empirical bias correction that recovers back 1,
    # the variance of the underlying AR(1) process.
    arP2.unbiased.samp <- mean(arP^2)/(mean(dat[sq.2,2]^2)+mean(-2*(1-a[j])*CrossProd*dat[sq.2,2])+ mean((1-a[j])^2*CrossProd^2))
    
    #Calculate each term to compare.
    first.term[i] <- mean(dat[sq.2,2]^2)
    second.term[i] <- mean(-2*(1-a[j])*CrossProd*dat[sq.2,2])
    third.term[i] <- (1-a[j])^2*mean(CrossProd^2)
    
  }
  
  # track the expected values according to Lemma 2.1
  # om3.prime is exactly the third term from Lemma 2.1
  om3.prime <- (1-a[j])^{2}*sum(diag(VarCov(t,a[j])%*%as.vector(P.alt[1:t,1])%*%P.alt[1,1:t]))
  om2 <- -2*(1-a[j])*P.alt[1,1]
  
  # differences between the expected values and the exact correction for each part
  # plus overall differences
  diff1[j] <- sqrt(n)*(1-mean(first.term))
  diff2[j] <- sqrt(n)*(om2-mean(second.term))
  diff3[j] <- sqrt(n)*(om3-mean(third.term))
  diff.total[j] <- sqrt(n)*((1-2*(1-a[j])*P.alt[1,1]+(1-a[j])^{2}*P.alt[1,1:t]%*%VarCov(t,a[j])%*%as.vector(P.alt[1:t,1]))-(mean(first.term)+mean(second.term)+mean(third.term)))
}

jpeg('a5sndCorrect.jpg')
hist(as.vector(1-2*(1-a[j])*P.alt[1,1]+(1-a[j])^{2}*P.alt[1,1:t]%*%VarCov(t,a[j])%*%as.vector(P.alt[1:t,1]))-(first.term+second.term+third.term), xlab = "diff", main = "AR = 0.5, nsim = 500, n = 1000;\n Differences between finite sample and asymptotic theory")
dev.off()
