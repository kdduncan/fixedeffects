# want to show that emprical second and fourth moment matches the "true" second and fourth moments.
# see Theorem 3.2.1. pg 91 from Brockwell and Davis (1991) and my attached pdf "FourthMoments.tex"
# for the empirical derivations

nsim <- 1000
true2 <- c(1:nsim)
true4 <- c(1:nsim)
diff2 <- c(1:nsim)
diff4 <- c(1:nsim)
error <- c(1:nsim)
t <- c(100,200,500,1000)


# fourth moment for AR(p), at t = 1000 I get varuance bounds around (-50,50)
# but this is also generally undersized, and changing the numbers of lags
for(i in 1:nsim){
  t = 1000
  sd = 2
  ARprocess <- arima.sim(n = t, list(ar = .8),
                         rand.gen = function(n, ...) rnorm(n,0,sd))
  
  MA <- c(1,ARMAtoMA(ar = c(.8), lag.max = 3000))
  
  MAprocess <- arima.sim(n = t, list(ma = .8), rand.gen = function(n, ...) rnorm(n,0,sd))
  
  approx2 <- (t)^{-1}*sum(ARprocess^2)
  approx4 <- (t)^{-1}*sum(ARprocess^4)
  
  trueSecond <- sd^2*sum(MA^2)
  trueFourth <- 3*sd^4*sum(MA^4)+2*sd^2*sum(MA^2)*sum(MA^2)

  diff2[i] <- trueSecond - approx2
  diff4[i] <- trueFourth - approx4
  
}

# cross products follow from 
test <- acf(ARprocess, lag.max = 10, type = "covariance")

par(mfrow=c(2,1))
hist(diff2)
hist(diff4)