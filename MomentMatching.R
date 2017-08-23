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
sims

### TO D)
# 1. Estimate moments from the AR(p) process error term.


