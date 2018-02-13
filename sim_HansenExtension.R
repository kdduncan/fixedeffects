### Study of Hansen (2004) extended to my paper

### To add to paper
## estimation of \alpha is removed from needing to estimate $\sigma_{\eta}^{2}$ since it is
# scalar in both the numerator and denominator, so cancels out.

setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

# functions
subProjection <- function(Z,block){
  # for each individual Z we calculate a projection matrix, and then divide by n
  seq.tmp <- seq(1,length(Z), by = block)
  seq.tmp.end <- seq(block,length(Z), by = block)
  tmp.total <- matrix(0, nrow = block, ncol = block)
  
  for(i in 1:length(seq.tmp)){
    tmp.total <- tmp.total + P(Z[seq.tmp[i]:seq.tmp.end[i]])
  }
  return(tmp.total/length(seq.tmp))
}

subProjectionLag <- function(Z,Zk, t){
  seq.tmp <- seq(1,length(Z), by = t)
  seq.tmp.end <- seq(t,length(Z), by = t)
  tmp.total <- matrix(0, nrow = t-1, ncol = t)
  
  seq.Z.tmp.end <- seq(t-1,length(Z), by = t)
  
  for(i in 1:length(seq.tmp)){
    tmp.indv <- solve(crossprod(Z[seq.tmp[i]:seq.tmp.end[i]]))
    tmp.total <- tmp.total + Zk[seq.tmp[i]:seq.Z.tmp.end[i]]%*%tmp.indv%*%t(Z[seq.tmp[i]:seq.tmp.end[i]])
  }
  return(tmp.total/length(seq.tmp))
}

subProjectionLast <- function(Z,Zk,Zj,t){
  seq.tmp <- seq(1,length(Z), by = t)
  seq.tmp.end <- seq(t,length(Z), by = t)
  tmp.total <- matrix(0, nrow = t, ncol = t)
  
  seq.Zk.tmp.end <- seq(t-1,length(Z), by = t)
  seq.Zj.tmp.end <- seq(t-1,length(Z), by = t)
  
  for(i in 1:length(seq.tmp)){
    tmp.indv <- Z[seq.tmp[i]:seq.tmp.end[i]]%*%solve(crossprod(Z[seq.tmp[i]:seq.tmp.end[i]]))
    tmp.total <- tmp.total + tmp.indv%*%Zk[seq.tmp[i]:seq.Zk.tmp.end[i]]%*%t(tmp.indv%*%Zj[seq.tmp[i]:seq.Zj.tmp.end[i]])
  }
  return(tmp.total/length(seq.tmp))
}

deltaG <- function(ar,t,Z){
  tmp <- matrix(0,length(ar),length(ar))
  
  Zk <- Z
  Zj <- Zk
  
  for(i in dim(tmp)[1]){
    for(j in dim(tmp)[2]){
      tmp[i,j] <- sum(-diag(toeplitz(ARcovFLag(.5,0,t))[1:5,1:4]%*%subProjectionLag(Z,Zk,t))
                      -diag(toeplitz(ARcovFLag(.5,0,t))[1:5,1:4]%*%subProjectionLag(Z,Zj,t))
                      +diag(toeplitz(ARcovFLag(.5,0,t))%*%subProjectionLast(Z,Zj,Zk,t)))
    }
  }
  return(1/(t-length(ar))*tmp)
}

deltaA <- function(ar,t,Z){
  tmp <- matrix(0,length(ar),length(ar))
  
  Zk <- Z
  Zj <- Z
  
  for(i in dim(tmp)[1]){
    for(j in dim(tmp)[2]){
      tmp[i,j] <- sum(-diag(toeplitz(ARcovFLag(.5,0,t))[1:5,1:4]%*%subProjectionLag(Z,Zk,t))
                      -diag(toeplitz(ARcovFLag(.5,0,t))[1:5,1:4]%*%subProjectionLag(Z,Zj,t))
                      +diag(toeplitz(ARcovFLag(.5,0,t))%*%subProjectionLast(Z,Zj,Zk,t)))
    }
  }
  return(1/(t-length(ar))*tmp)
}

ExpValue <- function(ar,t,Z){
  return(solve(toeplitz(ARcovF(ar,1))+deltaG(ar,t,Z))%*%(ARcovFLag(ar,1,1)+deltaA(ar,t,Z)))
}

ExpValueAR <- function(t,Z){
    return(function(ar) solve(toeplitz(ARcovF(ar,1))+deltaG(ar,t,Z))%*%(ARcovFLag(ar,1,1)+deltaA(ar,t,Z)))
}

ExpValueAR.input <- ExpValueAR(t,Z)

## computational inverse
## given y, and f(x), computes x such that f(x) = y$

inverse = function (f, lower = -.99, upper = .99) {
  function (y) uniroot((function (x) f(x) - y), lower = lower, upper = upper)[1]
}

expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)

OLS <- function( y, x, tol=1.e-07 ) { 
  qr.x <- qr(x, tol=tol, LAPACK=TRUE) 
  b<-qr.coef(qr.x, y) 
  ## I will need these later, too: 
  ## res<- qr.res(qr.x, y) 
  ## soa[i]<-b[2] 
  ## sigmas[i]<-sd(res) 
  b; 
} 

Iterate <- function(a.coef,Z){
  tmp <- a.coef
  tmp.prime <- -a.coef
  while((tmp - tmp.prime) > 0.000001){
    bias <- ExpValue(tmp,t,Z)-tmp
    tmp.prime <- tmp
    tmp <- a.coef - bias
    print(c(bias,tmp,tmp-a))
  }
  return(tmp)
}


# estimate PLM errors


require(plm)
nsim <- 1000
n <- 1000
t <- 5
a <- 0.5

dat <- data.frame(id = integer(),t = integer(), Y = double(),
                  X = double(), Z = double(), Err = double())

diff <- c(1:nsim)
diff2 <- c(1:nsim)
for(j in 1:nsim){
  
  for (i in 1:n){
    dat[(t*(i-1)+1):(t*i),1] <- i
    dat[(t*(i-1)+1):(t*i),2] <- c(1:t)
    
    x <- rnorm(t)
    #int <- rep(1:t)
    z <- rep(1,t)
    #rnorm(t)+0.5*x
    innovt <- rnorm(100+t+1)
    err <- if (a == 0) {
      innovt[2:(t+1)]
    } else{
      arima.sim(n = 100+t+1,  list(ar = a), innov = innovt[101:(101+t+1)], n.start = 1, start.innov = innovt[1:00])[1:t]
    }
    y <- err
    
    dat[(t*(i-1)+1):(t*i),3] <- y
    dat[(t*(i-1)+1):(t*i),4] <- x
    dat[(t*(i-1)+1):(t*i),5] <- z
    dat[(t*(i-1)+1):(t*i),6] <- err
  }
  
  plm.dat <- pdata.frame(dat, index = c("id","t"))
  # FGLS estimation
  # FGLS <- pggls(Y ~ X + diag(n)%x%z, data = plm.dat, model = "pooling")
  #summary(FGLS)
  # OLS
  #beta <- OLS(dat$Y,diag(n)%x%z)
  ols <- lm(Y ~ diag(n)%x%z, data = dat)
  
  # construct OLS estimator for $\alpha$
  seq1 <- seq(1,(n*t-t+1),by = t)
  seq2<- seq(t,(n*t),by = t)
  ids <- c()
  for(i in 1:n){
    ids <- c(ids, rep(i,(t-1)))
  }
  ARp <- data.frame(ID = ids,t = rep(c(1:(t-1)),n),Lead = ols$residuals[-seq1], Lag = ols$residuals[-seq2])
  
  
  a.coef <- OLS(ARp$Lead,ARp$Lag)
  estError <- a - a.coef
  
  # implement bias correction.
  
  Z <- plm.dat$Z
  Zk <- as.array(lead(plm.dat$Z,1))
  Zj <- Zk
  
  
  
  a.exp <- ExpValue(a,t,Z)
  diff[j] <- a.exp - a.coef 
  diff2[j] <- a- as.numeric(expInverse(a.coef))
}
# diff is not centered on zero. 
# n may not be high enough and there might be finite sample bias?

diff <- diff
#lol messed this up
diff2 <- diff2
# mean diff = 0.0039
#diff.og <- diff
#diff2.og <- diff2
#jpeg("estAR.jpg")
#plot(d2.og, main = "ar = 0.5, nsim = 250, n = 1000, t = 5\n Estimation of $\alpha$")
#dev.off()
