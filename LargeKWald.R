
set.seed(209)
require(lmtest)
require(aod)
require(sandwich)

mcdesign <- expand.grid(n = c(100,200,600),
                        t = c(5,10,20),
                        ar <- c(0.1,0.5),
                        e = c("rnorm"),
                        edf = c(1))
mcdesign <- unique(mcdesign)
colnames(mcdesign) <- c("n","t","a","e","edf")
row.names(mcdesign) <- seq_along(mcdesign$n)



rpval <- function(n,t, a, re) {
  x <-  diag(n) %x% rep(1,t)
  x.null <- matrix(1,nrow = n*t, ncol = 1)
  y <- c()
  
  for (i in 1:n){
    yt <- arima.sim(n = t, list(ar = a), rand.gen = function(n, ...) re(n))
    y <- cbind(y,yt)
  }
  y <- as.vector(y)
  inv <- solve(t(x) %*% x)
  Omega <- t(x) %*% (diag(n) %x% toeplitz(ARMAacf(a, lag.max = t-1))) %*% x
  
  
  null.reg <- lm(y ~ x.null-1)
  alt.reg <- lm(y ~ x-1)
  
  stats <- wald.test(Sigma = Omega, b = alt.reg$coef, L = diag(n), H0 = t(matrix(null.reg$coef, ncol = n, nrow = 1)))$result$chi2[1]
  
  c("Wald"    = pchisq(stats[1], n))
}

tval <- function(n,t, a, re) {
  x <-  diag(n) %x% rep(1,t)
  x.null <- matrix(1,nrow = n*t, ncol = 1)
  y <- c()
  
  for (i in 1:n){
    yt <- arima.sim(n = t, list(ar = a), rand.gen = function(n, ...) re(n))
    y <- cbind(y,yt)
  }
  y <- as.vector(y)
  inv <- solve(t(x) %*% x)
  Omega <- t(x) %*% (diag(n) %x% toeplitz(ARMAacf(a, lag.max = t-1))) %*% xW
  
  
  null.reg <- lm(y ~ x.null-1)
  alt.reg <- lm(y ~ x-1)
  
  stats <- wald.test(Sigma = Omega, b = alt.reg$coef, L = diag(n), H0 = t(matrix(null.reg$coef, ncol = n, nrow = 1)))$result$chi2[1]
  
  c("Wald"    = stats[1])
}


# the wald test converges to a normal distribution with mean N and var ...
# FIT <- fitdist(val, "norm")
# plot(FIT)

# second test is for the overrejection, which, under this asymptotic theory, should be quite high
#nsim <- 5000
#val <- c(1:nsim)
#for (i in 1:nsim){
#  val[i] <- pchisq(rpval(100,5,.1,rnorm), df = 100)
#}
#sum(val < .05)/nsim
# first test has it at .0482!


domc <- function(mcdesign, nsim, size = 0.05) {
  # constructs and executes a function call from a name or a function
  # and a list of arguments to be passed to it
  
  # rbind is the function, lapply(...) is the list of arguments
  # lapply returns a list of the same length as X, 
  # each element of which is the result of applying FUN to the corresponding element of X.
  
  # the function is...
  # simavg
  
  # rowMeans evaluates the mean of a row in a matrix
  # rx, px, re,... all just parse out the information from the design matrix
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- mean(with(mcdesign[i,], replicate(nsim, {
      re <- eval(paste("function(n)", e, "(n,", edf, ")"))
      rpval(n, t,a, re)
    })) < size)
    data.frame(mcdesign[i,], stat = "F-test", r.prob = simavg, row.names = seq_along(simavg))
  }))}

nsim <- 1000
waldmc <- domc(mcdesign,nsim)

val <- c(1:nsim)
val2 <- c(1:nsim)
for(i in 1:nsim){
  val[i] <- tval(100,5,.5,rnorm)
  val[i] <- rpval(100,5,.5,rnorm)
}