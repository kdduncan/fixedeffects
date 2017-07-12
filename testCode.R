library(aod)

n <- 100
t <- 5

step <- seq(from = 1, to = n*t, by = t)

at <- matrix(0,nrow = t, ncol = n)
F


for (i in 1:n){
  tmp <- runif(1,0,1)
  at[,i] <- tmp
  yt <- tmp + rnorm(t,0,1)
  
  y <- cbind(y,yt)
}
y <- as.vector(y)

d <- diag(n)
d2 <- rep(1,t)
D <- d %x% d2


reg1 <- lm(y ~ D-1)

y <- c()
for (i in 1:n){
  tmp <- c(runif(1,0,1),1:9)
 for (k in 2:t){
   tmp[k] <- 0.5*tmp[k-1]+runif(1,0,1)
 }
  
  yt <- at[,i]+tmp
  
  y <- cbind(y,yt)
}
y <- as.vector(y)

reg2 <- lm(y ~ D-1)

# under this AR process the resulting covariance matrix is 1 1/2 \\ 1/2 1

VCov <- matrix(c(1, 1/2, 1/4,1/8, 1/16,1/2,1,1/2,1/4,1/8, 1/4, 1/2,1,1/2,1/4,1/8,1/4,1/2,1,1/2,1/16,1/8,1/4,1/2,1), ncol = t, nrow = t)
PopVcov <- t(D)%*%kronecker(diag(n),VCov)%*%D

wald.test(PopVcov,reg2$coefficients,1:n)
