# This program tests the ability to estimate the second and fourth moments of the innovations
# for an AR(1) process using OLS residuals with persistent estimation error. It generalizes the
# procedure used in Calhoun (2011) to include covariance-stationary serial correlation that can be
# approximated by an AR(p) process

setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

################ REQUIRED FUNCTIONS################ 
mcdesign <- expand.grid(n = c(500), # number of observations
                        t = c(5),
                        a= c(0,0.5),
                        e = c("rnorm"),
                        edf = c(1), stringsAsFactors = FALSE)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$t)

# centered exponential distribution
re2 <- function(n) {rexp(n)-1 }

domc <- function(mcdesign, nsim) {
  do.call(rbind, lapply(seq_along(mcdesign$t), function(i) {
    # now generate data set and 
    
    simavg <- colMeans(as.matrix(with(mcdesign[i,], replicate(nsim, {
      W.alt <- diag(n) %x% rep(1,t)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,0,", edf, ")")}))
      dat <- dataGen(n,t,a,re)
      err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
      
      sq.1 <- seq(t-1,n*t-1,t)
      sq.2 <- seq(t,n*t,t)
      arP <- err.ols[sq.2] - a*err.ols[sq.1]
      arP.true<- dat[sq.2,1]-a*dat[sq.1,1]
      
      frth.true <- length(arP.true)^{-1}*sum(arP.true^4)
      omega <- OmegaCalc(n,a,VarCov(t,a))
      Snd <- SecondErrEstimation(arP,omega[1])
      frth.true-FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
    }))))
    data.frame(mcdesign[i,], stat = "Fourth Moment Error", Mean.Error = simavg, row.names = seq_along(simavg))
  }))
}



################ Simulation Size ############
nsim <- 500
#sims <- domc(mcdesign,nsim)

n = 500 # number of observations
t = 5
a= 0.9
re = rnorm

snd.err <- c(1:nsim)
frth.err <- c(1:nsim)
W.alt <- diag(n) %x% rep(1,t)
for(i in 1:nsim){
  
  dat <- dataGen(n,t,a,re)
  err.ols <- dat[,1]-crossprod(P(W.alt),dat[,1])
  
  sq.1 <- seq(t-1,n*t-1,t)
  sq.2 <- seq(t,n*t,t)
  arP <- err.ols[sq.2] - a*err.ols[sq.1]
  arP.true<- dat[sq.2,1]-a*dat[sq.1,1]
  
  snd.true <- length(arP.true)^{-1}*sum(arP.true^2)
  frth.true <- length(arP.true)^{-1}*sum(arP.true^4)
  omega <- OmegaCalc(n,a,VarCov(t,a))
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP, Snd, omega[1],omega[2],omega[3])
  snd.err[i] <- snd.true-Snd
  frth.err[i] <- frth.true - Frth
}
