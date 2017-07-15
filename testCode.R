# number of individuals and number of time periods
n <- 1000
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
  # Zp SHOULD be the projection matrix Z_{n}'(Z_{n}'Z_{n})^{-1}Z_{n}
  # currently my cases are for non-stochastic regressors shared across all individuals
  # so this is just the resulting non-stotchastic matrix
  
  # generate pairs
  # NOTE: in the paper I restrict this to eqch UNIQUE observation.
  # currently I don't know how to program this up, and do the algorithm over the full covariance matrix
  # this should imply longer run times, and the resulting matrix has extra dimensions
  # that will need to be inverted
  
  tmp <- list(1:t)
  pairs <- expand.grid(rep(tmp,2))
  
  # construct matrix
  dat <- matrix(e, ncol = t, nrow = n, byrow = TRUE)
  
  # construct sample moments and matrix
  vars <- c(1:dim(pairs)[1])
  for (i in 1:dim(pairs)[1]){
    vars[i] <- n^(-1)*sum(dat[,pairs[i,1]]*dat[,pairs[i,2]]) 
  }
  
 # resulting covariance matrix (currently empty)
  coefTmp <- matrix(0, nrow = dim(pairs)[1], ncol= dim(pairs)[1])
  
  # construct the matrix "b"
  for(a in 1:dim(pairs)[1]){
    for(b in 1:dim(pairs)[1]){
      

      
      # generate sum matrices...
      seq1 <- seq(from = pairs[b,1],to = (n-1)*t+pairs[b,1], by = t)
      seq2 <- seq(from = pairs[b,2], to = (n-1)*t+pairs[b,2], by = t)
      
      PtTmp <- c(1:t)
      PsTmp <- c(1:t)
      p2Tmp <- matrix(0, nrow = t, ncol = t)
      
      for (u in 1:t){
        seqU <- seq(from = u,to = (n-1)*t+u, by = t)
        jAU <-cbind(seq1,seqU)
        jBU <- cbind(seq2,seqU)
        PtTmp[u] <- sum(Zp[jAU])
        PsTmp[u] <- sum(Zp[jBU])
        
        for (v in 1:t){
          seqV <- seq(from = v,to = (n-1)*t+v, by = t)
          joint <- cbind(seq1,seqU)
          joint2 <-cbind(seq2,seqV)
          p2Tmp[u,v] <- n*sum(Pau*Pbv)
       } 
      }

      
      if((pairs[b,1] == pairs[a,1] & pairs[b,2] == pairs[a,2]) || (pairs[b,2] == pairs[a,1] & pairs[b,1] == pairs[a,2]) ){
        coefTmp[a,b] <- 1
      }
      
      # add P_{tu} to each term
      if(pairs[b,1] == pairs[a,1]){
        coefTmp[a,b] <- coefTmp[a,b] - PtTmp[pairs[b,1]]
      }
      if(pairs[b,2] == pairs[a,2]){
        coefTmp[a,b] <- coefTmp[a,b] - PsTmp[pairs[b,2]]
      }
      # add P_{tu}P_{sv} to each term...
      coefTmp[a,b] <- coefTmp[a,b] + p2Tmp[pairs[a,1],pairs[b,2]]
    }
  }
  return(solve(coefTmp)%*%vars)
}

e <- reg1$residuals


#generates fourth terms from erors with estimation error
FourthCrossFE <- function(n,t,e,Zp){
  tmp <- list(1:t)
  pairs <-expand.grid(rep(tmp,4))
  
  dat <- matrix(e, ncol = t, nrow = n, byrow = TRUE)
  
  #sample fourth moments
  fourth <- c(1:dim(pairs)[1])
  for (i in 1:dim(pairs)[1]){
    fourth[i] <- n^(-1)*sum(dat[,pairs[i,1]]*dat[,pairs[i,2]]*dat[,pairs[i,3]]*dat[,pairs[i,4]])  
  }
  
  tmpPairs <- t(apply(pairs, 1, sort))
  coefTmp <- matrix(0, nrow = dim(pairs)[1], ncol= dim(pairs)[1])
  
  for(a in 1:dim(pairs)[1]){
    for(b in 1:dim(pairs)[1]){
      if(pairs[b,1] == pairs[a,1]){
        coefTmp[a,b] <- coefTmp[a,b] - Zp[pairs[a,1],pairs[b,2]]
      }
      if(pairs[b,2] == pairs[a,2]){
        coefTmp[a,b] <- coefTmp[a,b] - Zp[pairs[b,2],pairs[b,2]]
      }
      
      if(identical(tmpPairs[a,],tmpPairs[b,])){
        coefTmp[a,b] <- 1
      }
      if(identical(tmpPairs[a,1:3],tmpPairs[b,1:3])){
        coefTmp[a,b] <- coefTmb[a,b]+0
      }
      coefTmp[a,b] <- coefTmp[a,b] + Zp[pairs[a,1],pairs[a,1]]*Zp[pairs[a,2],pairs[b,2]]*Zp[pairs[a,3],pairs[b,3]]*Zp[pairs[a,4],pairs[b,4]]
      
    }
  }
  return(coefTmp)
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



# since there are heterogenous intercepts, we need to control for this explicitly.
# the resulting matrix is nT x n
D <- diag(n) %x% rep(1,t)

dag <- rep(1,n*t)%*%solve(t(rep(1,n*t))%*%rep(1,n*t))%*%rep(1,n*t)
dag2 <- rep(1,t)%*%solve(t(rep(1,t))%*%rep(1,t))%*%rep(1,t)

reg1 <- lm(y ~ D-1)

#exact sample autocovariances
varCV <- VarCov(n,t,e)
fourthM <- FourthCross(n,t,e)
#bias corrected sample autocovariances
varCVFE <- VarCovFE(n,t,reg1$residuals,dag)
fourthMFE <- FourthCrossFE(n,t,reg1$residuals,dag2)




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
