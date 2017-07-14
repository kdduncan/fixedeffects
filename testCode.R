# number of individuals and number of time periods
n <- 100
t <- 3

# generating variance-covariance matrix from the unbiased errors
VarCov <- function(n,t,e){
  # need a way of taking a fixed $t$ and generating the autocovariance terms,
  
  # generates pair given a x
  tmp <- list(1:t)
  pairs <- unique(t(apply(expand.grid(rep(tmp,2)), 1, sort)))
  
  dat <- matrix(e, ncol = t, nrow = n, byrow = TRUE)
  
  vars <- c(1:dim(pairs)[1])
  for (i in 1:dim(pairs)[1]){
    vars[i] <- n^(-1)*sum(dat[,pairs[i,1]]*dat[,pairs[i,2]])  
  }
  b <- matrix(0,t,t)
  b[lower.tri(b, diag=TRUE)] <- vars
  return(t(b))
}

#generates fourth order terms from unbiased errors
FourthCross <- function(n,t,e){
  # need a way of taking a fixed $t$ and generating the autocovariance terms,
  
  # generates pair given a x
  tmp <- list(1:t)
  pairs <- unique(t(apply(expand.grid(rep(tmp,4)), 1, sort)))
  
  dat <- matrix(e, ncol = t, nrow = n, byrow = TRUE)
  
  fourth <- c(1:dim(pairs)[1])
  for (i in 1:dim(pairs)[1]){
    fourth[i] <- n^(-1)*sum(dat[,pairs[i,1]]*dat[,pairs[i,2]]*dat[,pairs[i,3]]*dat[,pairs[i,4]])  
  }
  return(fourth)
}

# generates variance-covariance matrix from errors with first stage estimation errors
VarCovFE <- function(n,t,e,Zp){
 #n,t as defined by the research grid
  #e as defined from the residual errors from OLS
  # Zp is the projection matrix from each individual.
  
  # generate pairs
  tmp <- list(1:t)
  pairs <- expand.grid(rep(tmp,2))
  
  # construct matrix
  dat <- matrix(e, ncol = t, nrow = n, byrow = TRUE)
  
  # construct sample moments and matrix
  vars <- c(1:dim(pairs)[1])
  for (i in 1:dim(pairs)[1]){
    vars[i] <- n^(-1)*sum(dat[,pairs[i,1]]*dat[,pairs[i,2]]) 
  }
  
  #construct matrix....
  # we construct the matrix by forming an upper triangular array e.g. 
  #\sigma_{11} ... \sigma_{1T} \sigma_{22} ... \sigma_{2T} ... \sigma_{TT}
  coefTmp <- matrix(0, nrow = dim(pairs)[1], ncol= dim(pairs)[1])
  
  # then, we know from my formula, that we have a term P_{Z_{i},tu}P_{Z_{i},sv} for each part
  # we have "1" for the term [1,1], [2,2],... and 2 for [1,2],...,  
  # and we have \sum_{u}P_{Z_{i},tu} and \sum_{u}P_{Z_{i},su}
  
  # for the super slow code...
  
  # note, I am not doing every pair, so I am throwing away a "large" amount of data.
  for(a in 1:dim(pairs)[1]){
    for(b in 1:dim(pairs)[1]){
      if((pairs[b,1] == pairs[a,1] & pairs[b,2] == pairs[a,2]) || (pairs[b,2] == pairs[a,1] & pairs[b,1] == pairs[a,2]) ){
        coefTmp[a,b] <- 1
      }
      
      # add P_{tu} to each term
      if(pairs[b,1] == pairs[a,1]){
        coefTmp[a,b] <- coefTmp[a,b] - Zp[pairs[a,1],pairs[b,2]]
      }
      if(pairs[b,2] == pairs[a,2]){
        coefTmp[a,b] <- coefTmp[a,b] - Zp[pairs[b,2],pairs[b,2]]
      }
      # add P_{tu}P_{sv} to each term...
      coefTmp[a,b] <- coefTmp[a,b] + Zp[pairs[a,1],pairs[a,1]]*Zp[pairs[b,2],pairs[b,2]]
    }
  }
  b <- matrix(1,t,t)
  b <- vars
  return(solve(coefTmp)%*%vars)
}

#generates fourth terms from erors with estimation error
FourthCrossFE <- function(n,t,e){
  
}

# we are imposing independence at the individual level, so block construct individual responses
step <- seq(from = 1, to = n*t, by = t)

# dgp with homoskedastic errors, zero intercept
y <- c()
e <- c()
for (i in 1:n){
  et <- rnorm(t,0,1)
  yt <- et
  
  y <- cbind(y,yt)
  e <- cbind(e,et)
}
y <- as.vector(y)
e <- as.vector(e)

test <- VarCov(n,t,e)
test

# since there are heterogenous intercepts, we need to control for this explicitly.
# the resulting matrix is nT x n
D <- diag(n) %x% rep(1,t)

dag <- rep(1,n*t)%*%solve(t(rep(1,n*t))%*%rep(1,n*t))%*%rep(1,n*t)
dag2 <- rep(1,t)%*%solve(t(rep(1,t))%*%rep(1,t))%*%rep(1,t)

reg1 <- lm(y ~ D-1)

test2 <- VarCovFE(n,t,reg1$residuals,dag2)



y <- c()
e <- c()
for (i in 1:n){
  tmp <- c(runif(1,0,1),1:(t-1))
 for (k in 2:t){
   tmp[k] <- 0.5*tmp[ k-1]+runif(1,0,1)
 }
  et <- tmp
  yt <- at[,i]+et
  
  y <- cbind(y,yt)
  e <- cbind(e,et)
}
y <- as.vector(y)
e <- as.vector(e)

reg2 <- lm(y ~ D-1)

# under this AR process the resulting covariance matrix is 1 1/2 \\ 1/2 1


VCov <- matrix(c(1, 1/2, 1/4,1/8, 1/16,1/2,1,1/2,1/4,1/8, 1/4, 1/2,1,1/2,1/4,1/8,1/4,1/2,1,1/2,1/16,1/8,1/4,1/2,1), ncol = t, nrow = t)
PopVcov <- t(D)%*%kronecker(diag(n),VCov)%*%D

wald.test(PopVcov,reg2$coefficients,1:n)

#generate indexes for the second moments


# generate indexes for the cross product fourth moments

tmp4 <- unique(t(apply(expand.grid(rep(x,4)), 1, sort)))
