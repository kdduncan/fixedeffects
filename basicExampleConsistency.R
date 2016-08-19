n <- c(100,200,300)
t <- 10

for(i in 1:length(n)){
  e <- rnorm(n[i]*t,0,1)
  x <- rnorm(n[i]*t,0,1)
  y <- x+e
  xi <- rnorm(t,0,1)
  xtemp <- matrix(0,nrow = n[i]*t, ncol = n[i])
  index <- seq(from = 1,to = n[i]*t, by = t)
  for(i in 1:n[i]){
   xtemp[c(index[i]:(index[i]+t-1)),i]<- rnorm(t,0,1)
  }
  reg1 <- lm(y~x-1)
  reg2 <- lm(y~xtemp-1)
}
