n <- 100
t <- 10

step <- seq(from = 1, to = n*t, by = t)

at <- matrix(0,nrow = t, ncol = n)
y <- c()


for (i in 1:n){
  tmp <- runif(1,0,1)
  at[,i] <- tmp
  yt <- tmp + rnorm(t,0,1)
  
  y <- cbind(y,yt)
}

d <- diag(n)
d2 <- rep(1,t)
D <- d %x% d2


lm(y ~ D-1)

nT <- c(100,200,300)
d
w <- t(d)%*%d
avgW <- (n*t)^(-1)*w
