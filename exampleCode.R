require(geoR)
require(car)
require(evmix)

nsim <- 5000
Frslt <- c(1:nsim)
FrsltTrue <- c(1:nsim)

for (j in 1:nsim){
  n <- 10
  t <- 5
  
  
  sub1 <- seq(1,n*t,by = t)
  sub2 <- seq(1,n*3, by = 3)
  # now matches Orme and Yamagata 2014
  x <- c() # shared coefficients
  z <- matrix(0,n*t,n*3) # stacked fixed effect regressors
  for (i in 1:n){
    xt <- cbind(matrix(1,t,1),matrix(runif(t,1,31),t,1))
    z3t <- c(5+runif(1,-0.5,.5))
    for (k in 2:t){
      z3t <- rbind(z3t,0.1*k+0.5*z3t[k-1]+runif(1,-0.5,0.5))
    }
    xt <- cbind(xt,z3t)
    x <- rbind(x,xt)
    z[sub1[i]:(sub1[i]+t-1),sub2[i]:(sub2[i]+2)] <- xt
  }
  
  sig <- rinvchisq(n*t,1,scale = (x[,2]-1)/30)
  
  # true model
  y <- x[,1]+x[,2]*2+x[,3]*3+rexp(n)-1
  
  # time series conditional heteroskedasticity
  u <- c()
  for (i in 1:n){
    t2 <- c(-49:T)
    ut <- c(0)
    sig2 <- c(0.5)
    for(t in 2:length(t2)){
      sig2 <- rbind(sig2,0.5+0.25*ut[t-1]+0.25*sig2[t-1])
      ut <- rbind(ut,sig2[t]*(rexp(1)-1))
    }
    ut <- ut[51:length(t2)]
    u <- c(u,ut)
  }
  
  yP <- x[,1]+x[,2]*2+x[,3]*3+u
  
  # here we are testing the case where each individual regressor is different
  individualReg <- lm(y ~ z-1)
  summary(individualReg)
  Frslt[j] <- linearHypothesis(individualReg, c("z1 = 1", "z4 = 1", "z7 = 1", "z10 = 1",
                                    "z13 = 1", "z16 = 1", "z19 = 1", "z22 = 1", "z25 = 1", "z28 = 1"))[2,6]
  
  
  trueModel <- lm(y ~ x-1)
  summary(trueModel)
}

hist(Frslt, freq = FALSE, breaks = 40)

count <- Frslt[Frslt <= 0.05]
test <- hist(Frslt, freq = FALSE, breaks = 40)
prob <- test$counts/nsim
sum(prob)
(411+143+115)/nsim #= 13.38% chance of being rejected

# note here that the null is rejected at the 5% level. So P(Reject) = P(x < 0.05) = 13.38%!!!
# this is much higher than the usual 5% rejection rate, which is what we tend to care about.

d <- density(Frslt)
plot(d)
