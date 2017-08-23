# matrix of fourth moment bias


#generates fourth terms from erors with estimation error
FourthCrossFE <- function(n,t,e,Zp){
  tmp <- list(1:t)
  pairs <-expand.grid(rep(tmp,4))
  pairs3 <- expand.grid(rep(tmp,3))
  
  dat <- matrix(e, ncol = t, nrow = n*t, byrow = TRUE)
  
  #sample fourth moments
  fourth <- c(1:dim(pairs)[1])
  for (i in 1:dim(pairs)[1]){
    fourth[i] <- n^(-1)*sum(dat[,pairs[i,1]]*dat[,pairs[i,2]]*dat[,pairs[i,3]]*dat[,pairs[i,4]])  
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
  
  
  coefTmp <- matrix(0, nrow = dim(pairs)[1], ncol= dim(pairs)[1])
  
  for(a in 1:dim(pairs)[1]){
    for(b in 1:dim(pairs)[1]){
      #who loves all the for loops? I do!!!
      
      seqS <- seq(from = pairs[b,1],to = (n-1)*t+pairs[b,1], by = t)
      seqT <- seq(from = pairs[b,2], to = (n-1)*t+pairs[b,2], by = t)
      seqU <- seq(from = pairs[b,3],to = (n-1)*t+pairs[b,3], by = t)
      seqV <- seq(from = pairs[b,4],to = (n-1)*t+pairs[b,4], by = t)
      
      PtTmp <- c(1:t)
      PsTmp <- c(1:t)
      PuTmp <- c(1:t)
      PvTmp <- c(1:t)
      
      pUVTmp <- matrix(0, nrow = t, ncol = t)
      pSUTmp <- matrix(0, nrow = t, ncol = t)
      pSVTmp <- matrix(0, nrow = t, ncol = t)
      pTSTmp <- matrix(0, nrow = t, ncol = t)
      pTUTmp <- matrix(0, nrow = t, ncol = t)
      pTVTmp <- matrix(0, nrow = t, ncol = t)
      
      pSUVTmp <- array(0,dim = c(t,t,t))
      pTUVTmp <- array(0,dim = c(t,t,t))
      pTSUTmp <- array(0,dim = c(t,t,t))
      pTSVTmp <- array(0,dim = c(t,t,t))
      
      pWXYZTmp <- array(0,dim = c(t,t,t,t)) 
      
      for (w in 1:t){
        seqW <- seq(from = w,to = (n-1)*t+w, by = t)
        
        PtTmp[w] <- sum(Zp[cbind(seqS,seqW)])
        PsTmp[w] <-  sum(Zp[cbind(seqT,seqW)])
        PuTmp[w] <-  sum(Zp[cbind(seqU,seqW)])
        PvTmp[w] <-  sum(Zp[cbind(seqV,seqW)])
        

        
        for (x in 1:t){
          seqX <- seq(from = x,to = (n-1)*t+x, by = t)
          
          pUVTmp[w,x] <- n*sum(Zp[cbind(seqU,seqW)]*Zp[cbind(seqX,seqV)])
          pSUTmp[w,x] <- n*sum(Zp[cbind(seqS,seqW)]*Zp[cbind(seqX,seqU)])
          pSVTmp[w,x] <- n*sum(Zp[cbind(seqW,seqS)]*Zp[cbind(seqX,seqV)])
          pTSTmp[w,x] <- n*sum(Zp[cbind(seqT,seqW)]*Zp[cbind(seqX,seqS)])
          pTUTmp[w,x] <- n*sum(Zp[cbind(seqT,seqW)]*Zp[cbind(seqU,seqX)])
          pTVTmp[w,x] <- n*sum(Zp[cbind(seqT,seqW)]*Zp[cbind(seqX,seqV)])

          for(z in 1:t){
           seqZ <-  seq(from = z,to = (n-1)*t+z, by = t)
           
           pSUVTmp[w,x,z] <- n^(2)*sum(Zp[cbind(seqW,seqS)]*Zp[cbind(seqU,seqX)]*Zp[cbind(seqZ,seqV)])
           pTUVTmp[w,x,z] <- n^(2)*sum(Zp[cbind(seqW,seqT)]*Zp[cbind(seqU,seqX)]*Zp[cbind(seqZ,seqV)])
           pTSUTmp[w,x,z] <- n^(2)*sum(Zp[cbind(seqT,seqW)]*Zp[cbind(seqX,seqS)]*Zp[cbind(seqZ,seqV)])
           pTSVTmp[w,x,z] <- n^(2)*sum(Zp[cbind(seqW,seqT)]*Zp[cbind(seqX,seqS)]*Zp[cbind(seqZ,seqU)])
           
            for(y in 1:t){
              seqY <- seq(from =x,to = (n-1)*t+x, by = t)
              
              pWXYZTmp[w,x,z,y] <- n^(3)*sum(Zp[cbind(seqT,seqW)]*Zp[cbind(seqX,seqS)]*Zp[cbind(seqW,seqY)]*Zp[cbind(seqZ,seqV)])
            }
          }
        } 
      }
      # all match
      if(identical(pairs[a,],pairs[b,])){
        coefTmp[b,a] <- 1
      }
      
      # 3 match, 4 possible
      if(pairs[b,1] == pairs[a,1] & pairs[b,2] == pairs[a,2] & pairs[b,3] == pairs[a,3]){
        coefTmp[b,a] <- coefTmp[b,a]-PvTmp[pairs[a,4]]
      }
      if(pairs[b,1] == pairs[a,1] & pairs[b,2] == pairs[a,2] & pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]-PuTmp[pairs[a,3]]
      }
      if(pairs[b,1] == pairs[a,1] & pairs[b,3] == pairs[a,3] & pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]-PsTmp[pairs[a,2]]
      }
      if(pairs[b,2] == pairs[a,2] & pairs[b,3] == pairs[a,3] & pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]-PtTmp[pairs[a,2]]
      }
      
      
      # 2 match, 6 possible
      
      if(pairs[b,3] == pairs[a,3] & pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]+pUVTmp[pairs[a,1],pairs[a,2]] #1,2
      }
      if(pairs[b,2] == pairs[a,2] & pairs[b,3] == pairs[a,3]){
        coefTmp[b,a] <- coefTmp[b,a]+pSUTmp[pairs[a,1],pairs[a,4]] #1,4
      }
      if(pairs[b,2] == pairs[a,2] & pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]+pSVTmp[pairs[a,1],pairs[a,3]] #1, 3
      }
      if(pairs[b,1] == pairs[a,1] & pairs[b,2] == pairs[a,2]){
        coefTmp[b,a] <- coefTmp[b,a]+pTSTmp[pairs[a,3],pairs[a,4]] #3,,4
      }
      if(pairs[b,1] == pairs[a,1] & pairs[b,3] == pairs[a,3]){
        coefTmp[b,a] <- coefTmp[b,a]+pTUTmp[pairs[a,2],pairs[a,4]] #2, 4
      }
      if(pairs[b,1] == pairs[a,1] & pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]+pTVTmp[pairs[a,2],pairs[a,3]] #2,3 
      }
      
      #1 match
      if(pairs[b,1] == pairs[a,1]){
        coefTmp[b,a] <- coefTmp[b,a]-pSUVTmp[pairs[a,2],pairs[a,3],pairs[a,4]]
      }
      if(pairs[b,2] == pairs[a,2]){
        coefTmp[b,a] <- coefTmp[b,a]-pTUVTmp[pairs[a,1],pairs[a,3],pairs[a,4]]
      }
      if(pairs[b,3] == pairs[a,3]){
        coefTmp[b,a] <- coefTmp[b,a]-pTSUTmp[pairs[a,1],pairs[a,2],pairs[a,3]]
      }
      if(pairs[b,4] == pairs[a,4]){
        coefTmp[b,a] <- coefTmp[b,a]-pTSVTmp[pairs[a,1],pairs[a,2],pairs[a,4]]
      }
      
      #0 match
      coefTmp[b,a] <- coefTmp[b,a]+pWXYZTmp[pairs[a,1],pairs[a,2],pairs[a,3],pairs[a,4]]
    }
  }
  
  reduc <- coefTmp%*%tMatrix
  reduc <- reduc[!duplicated(tmpPairs),]
  fReduc <- fourth[!duplicated(tmpPairs)]
  
  return(solve(reduc)%*%fReduc)
}

#number of individuals and number of time periods
n <- 1000
t <- 3


# num simulations
B <- 5
# true var cov structure
# we know
# E(e^{4}) = 3
# E(e^{3}e_{j}) = 0
# E(e^{2}e_{j}^{2}) = 1
# E(e^{2}e_{j}e_{k}) = 0
# E(e_{i}e_{j}e_{k}e_{l}) = 0

# Trying to figure how to set up the matrix something like?
# mu_{11,11} \mu_{11,12} ... \mu_{11,TT}
# mu_{12,11} ...
# ...
#\mu_{TT,...}

true <- matrix(c(3,0,0,0,1,0,0,0,1,
                 0,1,0,1,0,0,0,0,0,
                 0,0,1,0,0,0,1,0,0,
                 0,1,0,1,0,0,0,0,0,
                 1,0,0,0,3,0,0,0,1,
                 0,0,0,0,0,1,0,1,0,
                 0,0,1,0,0,0,1,0,0,
                 0,0,0,0,0,1,0,1,0,
                 1,0,0,0,1,0,0,0,3), nrow = 9, ncol = 9, byrow = TRUE)
# design matrix
des <- matrix(0,nrow = B,ncol = choose(t+3,4))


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
 
  
  
  
  # since there are heterogenous intercepts, we need to control for this explicitly.
  # the resulting matrix is nT x n
  D <- diag(n) %x% rep(1,t)
  
  #pZ
  dag <- rep(1,n*t)%*%solve(t(rep(1,n*t))%*%rep(1,n*t))%*%rep(1,n*t)
  
  reg1 <- lm(y ~ D-1)
  e <- reg1$residuals
  Zp <- dag
  
  #bias corrected sample autocovariances
  FourthCrossFER <- FourthCrossFE(n,t,reg1$residuals,dag)
  des[b,] <- t(FourthCrossFER)
  FourthCrossFER
}

hist(des[,1])

#save.image(file="FourthFEMC.RData")
