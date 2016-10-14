## setting up test simulation code for the within transformation to deal with
# estimating my test statistic
n <- 100
T <- 10

P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

## First I'm just showing that for both the true model and a misspecified but still linear model
## we can get consistent estimators for the within transformation estimators

sub1 <- seq(1,n*T,by = T)
sub2 <- seq(1,n*3, by = 3)


# set up regressors
x <- c() # shared coefficients
z <- matrix(0,n*T,n*3) # stacked fixed effect regressors, will just be the "fixed effect" version of x
w <- matrix(rcauchy(n*T*3),nrow = n*T, ncol = 3) # matrix of random shared regressors that aren't linearly dependent

for (i in 1:n){
  xt <- cbind(matrix(1,T,1),matrix(runif(n,1,31),T,1))
  z3t <- c(5+runif(1,-0.5,.5))
  for (t in 2:T){
    z3t <- rbind(z3t,0.1*t+0.5*z3t[t-1]+runif(1,-0.5,0.5))
  }
  xt <- cbind(xt,z3t)
  x <- rbind(x,xt)
  z[sub1[i]:(sub1[i]+T-1),sub2[i]:(sub2[i]+2)] <- xt
}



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

y <- x[,1]+x[,2]*2+x[,3]*3+u
y2 <- w[,1]+w[,2]+w[,3]+rowSums(z)+u

#annihilator matrices
Mx <- diag(n*T)-P(w)
Mz <- diag(n*T)-P(z)

# matrices required
MxE <- crossprod(Mx,u)
MxZ <- crossprod(Mx,z)
MxY <- crossprod(Mx,y)
MxY2 <- crossprod(Mx,y2)

reg1 <- lm(y ~ z-1)
reg2 <- lm(MxY ~ MxZ-1) # results check out

regA <- lm(y2 ~ w + z - 1)
regB <- lm(MxY2 ~ MxZ-1) # results check out

g <- solve(crossprod(MxZ,MxZ))%*%crossprod(MxZ,y) # this is the estimator for gamma suggested in Duncan (2016)

Pn <- P(MxZ) #matrix we are mostly pulling from. so now need to pull from this matrix appropriately.



