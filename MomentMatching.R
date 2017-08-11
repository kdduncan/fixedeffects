# want to show that emprical second and fourth moment matches the "true" second and fourth moments.
# see Theorem 3.2.1. pg 91 from Brockwell and Davis (1991) and my attached pdf "FourthMoments.tex"
# for the empirical derivations


mcdesign <- expand.grid(t = c(100,500,1000,5000), # number of observations
                        a= c(0.1,0.5),
                        e = c("rnorm","rt","re2"),
                        edf = c(5, 30), stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$t)

# centered exponential distribution
re2 <- function(n) {rexp(n)-1 }



domc <- function(mcdesign, nsim) {
  do.call(rbind, lapply(seq_along(mcdesign$t), function(i) {
    simavg <- colMeans(as.matrix(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(t,", edf, ")")}))
      FourthCross(t,1,1,1,1,a,re)
    }))))
    data.frame(mcdesign[i,], stat = "Fourth Moment Error", Mean.Error = simavg, row.names = seq_along(simavg))
  }))
}

VarCov <- function(n,t,s,ar,re){
  innov <- re(n)
  ARprocess <- arima.sim(n = n, list(ar = ar),innov = innov)
  
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  sd <- sqrt(mean(innov^2))
  approx2 <- (n)^{-1}*sum(ARprocess[t:(n-abs(t-s))]*ARprocess[s:n])
  trueSecond <- sd^2*sum(MA^2)
  diff <- trueSecond - approx2
  
  return(diff)
}

FourthCross <- function(n,t,s,u,v,ar,re){
  # innovation process
  innov <- re(n)
  sd <- sqrt(mean(innov^2))
  iFourth <- mean(innov^4)
  
  # AR process and inverted MA process
  ARprocess <- arima.sim(n = n, list(ar = ar),innov = innov)
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  # now we order t,s,u,v from largest to smallest
  order <- c(t,s,u,v)
  approx4 <- (n)^{-1}*sum(ARprocess[order[1]:(n-abs(order[1]-order[4]))]*ARprocess[order[2]:(n-abs(order[2]-order[4]))]
                          *ARprocess[order[3]:(n-abs(order[3]-order[4]))]*ARprocess[order[4]:n])
  trueFourth <-(iFourth*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
                                  *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
                                  *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
                                  *MA[1:(length(MA)-abs(order[1]-order[4]))])
    +sd^4*sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
    +sd^4*sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
    +sd^4*sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
    -sd^4*(sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))]
            *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[1]-order[2]))]*MA[1:(length(MA)-abs(order[4]-order[1]))])
          +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))]
            *MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
          +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))]
            *MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])))
  
  diff <- approx4 - trueFourth
  
  return(diff)
}


nsim <- 1000
sims <- domc(mcdesign,nsim)






#### OLD CODE

diff2 <- matrix(0,nsim,nsim)
diff4 <- matrix(0,nsim,nsim)
hypothesis <- c(1:nsim)
# fourth moment for AR(p), at t = 1000 I get varuance bounds around (-50,50)
# but this is also generally undersized, and changing the numbers of lags
for(j in 1:nsim){
  for(i in 1:nsim){
    t = 2000
    sd = 2
    ARprocess <- arima.sim(n = t, list(ar = .8),
                           rand.gen = function(n, ...) rnorm(n,0,sd))
    
    MA <- c(1,ARMAtoMA(ar = c(.8), lag.max = 3000))
    
    approx2 <- (t)^{-1}*sum((ARprocess)^2)
    approx4 <- (t)^{-1}*sum((ARprocess)^4)
    
    trueSecond <- sd^2*sum(MA^2)
    # this is basically just the variance of a quagratic form, right? and we know what this is, particularly when i = j = k = 0
    trueFourth <-3*sd^4*sum(MA^2)*sum(MA^2)
    #3*sd^4*sum(MA^4)+
    diff2[i,j] <- trueSecond - approx2
    diff4[i,j] <- trueFourth - approx4
  }
  hypothesis[j] <- mean(diff4)
}

par(mfrow=c(2,1))
hist(diff2)
hist(diff4)

sims