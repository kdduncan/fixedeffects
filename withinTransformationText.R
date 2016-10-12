## setting up test simulation code for the within transformation to deal with
# estimating my test statistic

P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

sub1 <- seq(1,n*T,by = T)
sub2 <- seq(1,n*3, by = 3)

x <- c() # shared coefficients
z <- matrix(0,n*T,n*3) # stacked fixed effect regressors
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
    ut <- rbind(ut,sig2[t]*re(1))
  }
  ut <- ut[51:length(t2)]
  u <- c(u,ut)
}

y <- x[,1]+x[,2]*2+x[,3]*3+u

#annihilator matrices
Mx <- diag(n*t)-P(x)
Mz <- diag(n*t)-P(z)

# matrices required
MxE <- crossprod(Mx,u)
MxZ <- crossprod(Mx,z)
MxY <- crossprod(Mx,y)

g <- crossprod(P(MxZ),MxY) # this is the estimator for gamma suggested in Duncan (2016)

Pn <- P(MxZ) #matrix we are mostly pulling from 

