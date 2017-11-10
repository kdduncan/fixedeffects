### Study of Hansen (2004) extended to my paper

# want to test the case where there is one shared regressor
# a single intercept fixed effect, plus a dependent covariate
# on the shared regressor
require(plm)

n <- 100
t <- 5
a <- 0.5

dat <- data.frame(id = integer(),t = integer(), Y = double(),
                  X = double(), Z = double(), Err = double())
for (i in 1:n){
  dat[(t*(i-1)+1):(t*i),1] <- i
  dat[(t*(i-1)+1):(t*i),2] <- c(1:t)
  
  x <- rnorm(t)
  int <- rep(1:t)
  z <- rnorm(t)+0.5*x
  innovt <- rnorm(t+1)
  err <- if (a == 0) {
    innovt[2:(t+1)]
  } else{
    arima.sim(n = t+1,  list(ar = a), innov = innovt[2:(t+1)], n.start = 1, start.innov = innovt[1])[1:t]
  }
  y <- 1+x+z*.7+err
  
  dat[(t*(i-1)+1):(t*i),3] <- y
  dat[(t*(i-1)+1):(t*i),4] <- x
  dat[(t*(i-1)+1):(t*i),5] <- z
  dat[(t*(i-1)+1):(t*i),6] <- err
}

plm.dat <- plm.data(dat, index = c("id","t"))
# FGLS estimation
FGLS <- pggls(Y ~ X + Z, data = plm.dat, model = "pooling")
summary(FGLS)
# OLS
OLS <- plm(Y ~ X + Z, data = plm.dat, model = "pooling")
summary(OLS)

seq1 <- seq(1,(n*t-t+1),by = t)
seq2<- seq(t,(n*t),by = t)
ids <- c()
for(i in 1:n){
  ids <- c(ids, rep(i,(t-1)))
}
ARp <- data.frame(ID = ids,t = rep(c(1:(t-1)),n),Lead = OLS$residuals[-seq1], Lag = OLS$residuals[-seq2])

a.coef <- solve(t(ARp$Lead)%*%ARp$Lead)%*%t(ARp$Lead)%*%ARp$Lag
estError <- a - a.coef
# for an AR(1) process, we know that the ACF is...
# \sigma^{2}*a^{j}/(1-a^2)
# since \sigma^{2} = 1,
# dA/da = a^{j}/(1-a^{2})+2a^{j}/(1-a^{2})^2
# which is continuous for all -1 < a < 1
# implied by cov-stationary

# now need to generate a_{T}(\hat \alpha)....

# for an AR(1) process, we have..
acfG <- function(a){
  return(1/(1-a^{2}))
}

acfA <- function(a){
  return(a^{j}/(1-a^{j}))
}


summary(a)
