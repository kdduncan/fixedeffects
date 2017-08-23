# VarCovFE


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
        PtTmp[u] <- sum(Zp[cbind(seq1,seqU)])
        PsTmp[u] <- sum(Zp[cbind(seq2,seqU)])
        Pau <- Zp[cbind(seq1,seqU)]
        
        for (v in 1:t){
          seqV <- seq(from = v,to = (n-1)*t+v, by = t)

          Pbv <- Zp[cbind(seq2,seqV)]
          p2Tmp[u,v] <- n*sum(Pau*Pbv)
        } 
      }
      
      
      if((pairs[b,1] == pairs[a,1] & pairs[b,2] == pairs[a,2])){
        coefTmp[b,a] <- 1
      }
      
      # add P_{tu} to each term (is this behaving)
      if(pairs[b,1] == pairs[a,1]){
        coefTmp[b,a] <- coefTmp[b,a] - PtTmp[pairs[a,1]]
      }
      if(pairs[b,2] == pairs[a,2]){
        coefTmp[b,a] <- coefTmp[b,a] - PsTmp[pairs[a,2]]
      }
      # add P_{tu}P_{sv} to each term...
      coefTmp[b,a] <- coefTmp[b,a] + p2Tmp[pairs[a,1],pairs[b,2]]
    }
  }
  
  tmpPairs <- t(apply(pairs, 1, sort))
  uniquePairs <- unique(tmpPairs)
  tMatrix <- matrix(0,nrow = dim(tmpPairs)[1],ncol = dim(uniquePairs)[1])
  
  for(a in 1:dim(tmpPairs)[1]){
    for(b in 1:dim(uniquePairs)[1]){
      if(identical(tmpPairs[a,],uniquePairs[b,])){
        tMatrix[a,b] <- 1
      }
    }
  }
  
  reduc <- coefTmp%*%tMatrix
  reduc <- reduc[!duplicated(tmpPairs),]
  fReduc <- vars[!duplicated(tmpPairs)]

  return(solve(coefTmp)%*%vars)
}




# number of individuals and number of time periods
n <- 1000
t <- 3


# num simulations
B <- 1
# true var cov structure
true <- c(1,0,0,0,1,0,0,0,1)

# design matrix
des <- matrix(0,nrow = B,ncol =9)


for(b in 1:B){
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
  
  dag <- kronecker(diag(n),rep(1,t)%*%solve(t(rep(1,t))%*%rep(1,t))%*%rep(1,t))
  
  reg1 <- lm(y ~ D-1)
  
  e <- reg1$residuals
  Zp <- dag
  
  #bias corrected sample autocovariances
  varCVFE <- VarCovFE(n,t,reg1$residuals,dag)
  des[b,] <- t(varCVFE-true)
}
dev.off()
par(mfrow=c(3,3))
hist(des[,1])
hist(des[,2])
hist(des[,3])
hist(des[,4])
hist(des[,5])
hist(des[,6])
hist(des[,7])
hist(des[,8])
hist(des[,9])

#an interesting point of this is that the terms along the upper triangular graphs are all the
# inverse of the lower triangular graph.


#save.image(file="VarCovFEMC.RData")
