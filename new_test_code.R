set.seed(50014)
setwd("~/papers/fixedeffects_reset")
load("testCode.Rdata")
library(matrixcalc)
library(tidyr)
library(boot)
library(plm)
#detach("package:ggmap",unload = TRUE)

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

a.est <- function(Y,t,W.null,W.alt){
  n <- length(Y)/t
  ols <- lm(Y ~ W.alt-1)
  ARp <- data.frame(Lead = ols$residuals[-seq(1,(n*t-t+1),by = t)], Lag = ols$residuals[-seq(t,(n*t),by = t)])
  a.coef <- lm(ARp$Lead ~ ARp$Lag-1)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function(x) ExpValueAR.input(x), lower = -.99, upper = .99)
  return(tryCatch({as.numeric(expInverse(a.coef$coef[1]))},error=function(e){NA}))
}

a.fast.single <- function(sigmasq,t,s,u,MA){
  diff <- abs(s-u)
  
  return(sigmasq*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)]))
}

Fourth.Recover <- function(ols.null,Snd,ar,t,s,u,v){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  
  A <- (sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
        +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
        +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
        *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))]))
  B <- sum(MA[(1+abs(order[1]-order[4])):length(MA)]
           *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
           *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
           *MA[1:(length(MA)-abs(order[1]-order[4]))])
  mu <- mean(ols.null^4)/B+Snd^2*(3-A/B)
  return(mu)
}

Fourth.2 <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  return((Frth-3*Snd^2)*sum(MA[(1+abs(order[1]-order[4])):length(MA)]
                            *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
                            *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
                            *MA[1:(length(MA)-abs(order[1]-order[4]))])
         +Snd^2*(sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
                 *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
                 +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
                 *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
                 +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
                 *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))])))
}

snd.boot.ind <- function(x,t,s,u){
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,1]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,1]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  return((length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))
}

ind.mse.pair <- function(x){
  return(x[1]*x[2])
}

snd.boot.mat <- function(x,t,s,u){
  
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,1]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,1]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  mat.k.1 <- matrix(0,nrow=n*t,ncol=n*t)
  mat.k.2 <- matrix(0,nrow=n*t,ncol=n*t)
  
  mat.k.1[cbind(t*(ids[,1]-1)+s,t*(ids[,2]-1)+u)] <- 1
  mat.k.2[cbind(t*(ids[,2]-1)+s,t*(ids[,1]-1)+u)] <- 1
  
  A <- matrix(0,nrow = n*t,ncol = n*t)
  seq.1 <- seq(s,n*t,by = t)
  seq.2 <- seq(u,n*t,by=t)
  A[cbind(seq.1,seq.2)] <- 1
  
  P.mid <- (A-(mat.k.1+mat.k.2))
  return(list("rslt" = (length(ids))^{-1}*t(x)%*%P.mid%*%x,"P" = P.mid,"sum" = (length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))) 
}

frth.boot.ind <- function(x,t,s,u,v,w){
  
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  X.s <- x[t*(ids[,1]-1)+s]
  X.u <- x[t*(ids[,1]-1)+u]
  X.v <- x[t*(ids[,1]-1)+v]
  X.w <- x[t*(ids[,1]-1)+w]
  
  Y.s <- x[t*(ids[,2]-1)+s]
  Y.u <- x[t*(ids[,2]-1)+u]
  Y.v <- x[t*(ids[,2]-1)+v]
  Y.w <- x[t*(ids[,2]-1)+w]
  
  snd.su <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.u-Y.u))
  snd.vw <- (length(ids))^{-1}*sum((X.v-Y.v)*(X.w-Y.w))
  snd.sv <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.v-Y.v))
  snd.uw <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.w-Y.w))
  snd.sw <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.w-Y.w))
  snd.uv <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.v-Y.v))
  
  frth.pooled <- (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w)-2*(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv))
  
  return(frth.pooled)
}

DubSum <- function(n,t,s,u,v,w,P.star){
  sum <- 0
  for(i in 1:n){
    for(j in 1:n){
      ind1 <- t*(i-1)+s
      ind2 <- t*(j-1)+u
      ind3 <- t*(i-1)+v
      ind4 <- t*(j-1)+w
      
      sum <- sum+P.star[ind1,ind2]*P.star[ind3,ind4]
    }
  }
  
  sum
}

matDubSum <- function(n,t,s,u,v,w,P.star){
  
  seq1 <- seq(s,n*t,by=t)
  seq2 <- seq(u,n*t,by=t)
  seq3 <- seq(v,n*t,by=t)
  seq4 <- seq(w,n*t,by=t)
  
  df <- data.frame(seq1, seq2, seq3,seq4)
  tmp.grid <- expand(df, nesting(seq1, seq2), nesting(seq3, seq4)) 
  
  P.sum <- sum(apply(tmp.grid,1,function(x){sum(P.star[x[1],x[2]])*sum(P.star[x[3],x[4]])}))
  
  P.sum
}

VarEst <- function(n,t,frth.indices,frth.true,Omega.true,P.star){
  
  Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
  
  sum <- 0
  for(i in 1:dim(frth.indices)[1]){
    s <-frth.indices[i,1]
    u <-frth.indices[i,2]
    v <-frth.indices[i,3]
    w <-frth.indices[i,4]
    
    seq1 <- seq(s,n*t,by = t)
    seq2 <- seq(u,n*t,by = t)
    seq3 <- seq(v,n*t,by = t)
    seq4 <- seq(w,n*t,by = t)
    
    
    mu.lead <- frth.true[i]*sum(P.star[cbind(seq1,seq2)]*P.star[cbind(seq3,seq4)])
    sigma.suvw.lead <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[cbind(seq1,seq2)]*P.star[cbind(seq3,seq4)])
    sigma.svuw.lead <- Omega.mat[s,v]*Omega.mat[w,u]*sum(P.star[cbind(seq1,seq3)]*P.star[cbind(seq2,seq4)])
    sigma.swuv.lead <- Omega.mat[s,w]*Omega.mat[u,v]*sum(P.star[cbind(seq1,seq4)]*P.star[cbind(seq2,seq3)])
    
    sigma.suvw <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[cbind(seq1,seq2)])*sum(P.star[cbind(seq3,seq4)])
    sigma.svuw <- Omega.mat[s,v]*Omega.mat[u,w]*DubSum(n,t,s,v,u,w,P.star)
    sigma.swuv <- Omega.mat[s,w]*Omega.mat[u,v]*DubSum(n,t,s,w,u,v,P.star)
    
    sum <- sum + mu.lead-sigma.suvw.lead-sigma.svuw.lead-sigma.swuv.lead+sigma.suvw+sigma.svuw+sigma.swuv
  }
  
  sum
}


# Want to estimate the variance of a panel-quadratic form
# the panel-quadratic form is mean zero
# this leads to a lead term of
# \sum_{suvw}\sum_{i}e_{is}e_{iu}e_{iv}e_{iw}P_{t(i-1)+s,t(i-1)+u}P_{t(i-1)+v,t(i-1)+w}
# \approx \sum_{suvw}\mu_{suvw}\sum_{i}P_{t(i-1)+s,t(i-1)+u}P_{t(i-1)+v,t(i-1)+w}

# the second term now has three sub-parts
# \sum_{suvw}\sum_{i}\sum_{j}e_{is}e_{iu}e_{jv}e_{jw}P_{t(i-1)+s,t(i-1)+u}P_{t(j-1)+v,t(j-1)+w}
# \approx \sum_{suvw} Omega[s,u]Omega[v,w]P_{t(i-1)+s,t(i-1)+u}P_{t(j-1)+v,t(j-1)+w}

# \sum_{suvw}\sum_{i}\sum_{j}e_{is}e_{jv}e_{iu}e_{jw}P_{t(i-1)+s,t(i-1)+u}P_{t(j-1)+u,t(j-1)+w}
# \approx \sum_{suvw} Omega[s,v]Omega[u,w]P_{t(i-1)+s,t(j-1)+v}P_{t(j-1)+u,t(j-1)+w}

# \sum_{suvw}\sum_{i}\sum_{j}e_{is}e_{jw}e_{iu}e_{jv}P_{t(i-1)+s,t(i-1)+w}P_{t(j-1)+u,t(j-1)+v}
# \approx \sum_{suvw} Omega[s,w]Omega[u,v]P_{t(i-1)+s,t(j-1)+w}P_{t(j-1)+u,t(j-1)+v}

# the remaining terms are mean zero, and while important for the exact calc
# average to zero in probability, thus I avoid them from the exact calculation

# I feed in exact data Y, number of individiuals n, number of time periods t,
# the number of indices that moments need to be calculated for of the type (s,u,v,w)
# the true moments for each of those fourth moments, frth.true
# and the variance covariance array, Omega.true
# then the weighting matrix for the quadratic form, P.star
matVarEstexact <- function(Y,n,t,frth.indices,frth.true,Omega.true,P.star){
  
  # turn the array of second moments into a matrix
  Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
  
  # set up sums for all the different ways I am looking to calculate terms
  sum <- 0
  sum.approx <- 0
  
  mu.exact <- 0
  mu.approx <- 0
  mu.fast <- 0
  
  sigma.suvw.ex <- 0
  sigma.svuw.ex <- 0
  sigma.swuv.ex <- 0
  
  sigma.suvw.ap <- 0
  sigma.svuw.ap <- 0
  sigma.swuv.ap <- 0
  
  sigma.suvw.fa <- 0
  sigma.svuw.fa <- 0
  sigma.swuv.fa <- 0
  
  for(k in 1:dim(frth.indices)[1]){
    
    # for each k in frth index, extract the time variables
    s <-frth.indices[k,1]
    u <-frth.indices[k,2]
    v <-frth.indices[k,3]
    w <-frth.indices[k,4]

    # set up individuals to sum over
    ind1 <- seq(1,n,by = 1)
    ind2 <- seq(1,n,by = 1)
    
    # creates the sum i,j !neq i
    ind <- expand(data.frame(ind1,ind2), ind1,ind2)
    ind <- ind[ind$ind1 != ind$ind2,]
    
    # calculate the leading term
    mu.fast <- mu.fast+frth.true[k]*(sum(P.star[t*(ind1-1)+s,t*(ind1-1)+u]*P.star[t*(ind1-1)+v,t*(ind1-1)+w]))

    # for each calculate the double sum
    sigma.suvw.fa <- sigma.suvw.fa + Omega.mat[s,u]*Omega.mat[v,w]*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[1]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[2]-1)+w]})))
    sigma.svuw.fa <- sigma.svuw.fa + Omega.mat[s,v]*Omega.mat[u,w]*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[1]-1)+v,t*(x[2]-1)+w]})))
    sigma.swuv.fa <- sigma.swuv.fa + Omega.mat[s,w]*Omega.mat[u,v]*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[1]-1)+w]})))
    
    mu.exact <- mu.exact+sum(Y[t*(ind1-1)+s]*Y[t*(ind1-1)+u]*Y[t*(ind1-1)+v]*Y[t*(ind1-1)+w]*P.star[t*(ind1-1)+s,t*(ind1-1)+u]*P.star[t*(ind1-1)+v,t*(ind1-1)+w])
    
    # Now want to check this matrix version against the true double sums (even these are off)
    for(i in 1:n){
      
      # calculate the exact term in the sum
      mu.exact <- mu.exact +Y[t*(i-1)+s]*Y[t*(i-1)+u]*Y[t*(i-1)+v]*Y[t*(i-1)+w]*P.star[t*(i-1)+s,t*(i-1)+u]*P.star[t*(i-1)+v,t*(i-1)+w] 
      
      # first stage approximation replacing E(y's) with the moment, but checking the exact sum
      mu.approx <- mu.approx + frth.true[k]*P.star[t*(i-1)+s,t*(i-1)+u]*P.star[t*(i-1)+v,t*(i-1)+w] 

      # now checking the double sum's
      for(j in 1:n){
        
        # each of these makes sures i != j before updating
        sigma.suvw.ex <- sigma.suvw.ex + ifelse(i != j,{
          
          tmp.sum <- 0
          
          tmp.sum <- tmp.sum+Y[t*(i-1)+s]*Y[t*(i-1)+u]*Y[t*(j-1)+v]*Y[t*(j-1)+w]*P.star[t*(i-1)+s,t*(i-1)+u]*P.star[t*(j-1)+v,t*(j-1)+w]
          
          tmp.sum
          
        },0)
        
        sigma.svuw.ex <- sigma.svuw.ex + ifelse(i != j,{
          tmp.sum <- 0
          
          tmp.sum <- tmp.sum+Y[t*(i-1)+s]*Y[t*(j-1)+u]*Y[t*(i-1)+v]*Y[t*(j-1)+w]*P.star[t*(i-1)+s,t*(j-1)+u]*P.star[t*(i-1)+v,t*(j-1)+w]
          
          tmp.sum
        },0)
        
        sigma.swuv.ex <- sigma.swuv.ex + ifelse(i != j,{
          tmp.sum <- 0
          
          tmp.sum <- tmp.sum+Y[t*(i-1)+s]*Y[t*(j-1)+u]*Y[t*(j-1)+v]*Y[t*(i-1)+w]*P.star[t*(i-1)+s,t*(j-1)+u]*P.star[t*(j-1)+v,t*(i-1)+w]

          tmp.sum
        },0)
        
        sigma.suvw.ap <- sigma.suvw.ap + ifelse(i !=j, {
          tmp.sum <- 0
          
          tmp.sum <- tmp.sum+Omega.mat[s,u]*Omega.mat[v,w]*P.star[t*(i-1)+s,t*(i-1)+u]*P.star[t*(j-1)+v,t*(j-1)+w]

          tmp.sum
        },0)
        
        sigma.svuw.ap <- sigma.svuw.ap + ifelse(i !=j, {
          tmp.sum <- 0
          
          tmp.sum <- tmp.sum+Omega.mat[s,v]*Omega.mat[u,w]*P.star[t*(i-1)+s,t*(j-1)+u]*P.star[t*(i-1)+v,t*(j-1)+w]

          tmp.sum
        },0)
        
        sigma.swuv.ap <- sigma.swuv.ap + ifelse(i !=j, {
          tmp.sum <- 0
          
          tmp.sum <- tmp.sum+Omega.mat[s,w]*Omega.mat[u,v]*P.star[t*(i-1)+s,t*(j-1)+u]*P.star[t*(j-1)+v,t*(i-1)+w]
          
          tmp.sum
        },0)
      }
    }
  }  
  
  sum        <- mu.exact + sigma.suvw.ex + sigma.svuw.ex + sigma.swuv.ex
  sum.approx <- mu.approx+ sigma.suvw.ap + sigma.svuw.ap + sigma.swuv.ap
  sum.fast   <- mu.fast  + sigma.suvw.fa + sigma.svuw.fa + sigma.swuv.fa
  
  return(c("exact" = sum,"approx" = sum.approx,"fast" = sum.fast,
           "mu.ex" = mu.exact,
           "mu.ap" = mu.approx,
           "mu.fa" = mu.fast,
           "suvw.ex" = sigma.suvw.ex,
           "svuw.ex" = sigma.svuw.ex,
           "swuv.ex" = sigma.swuv.ex,
           "suvw.fa" = sigma.suvw.fa,
           "svuw.fa" = sigma.svuw.fa,
           "swuv.fa" = sigma.swuv.fa,
           "suvw.ap" = sigma.suvw.ap,
           "svuw.ap" = sigma.svuw.ap,
           "swuv.ap" = sigma.swuv.ap))
}

matVarEst <- function(n,t,frth.indices,frth.true,Omega.true,P.star){
  
  Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
 
  mu.fast <- 0
  
  sigma.suvw.fa <- 0
  sigma.svuw.fa <- 0
  sigma.swuv.fa <- 0
  
  
  
  for(k in 1:dim(frth.indices)[1]){

    s <-frth.indices[k,1]
    u <-frth.indices[k,2]
    v <-frth.indices[k,3]
    w <-frth.indices[k,4]
    
    ind1 <- seq(1,n,by = 1)
    ind2 <- seq(1,n,by = 1)
    
    ind <- expand(data.frame(ind1,ind2), ind1,ind2)
    
    mu.fast <- mu.fast + (frth.true[k]-Omega.mat[s,u]*Omega.mat[v,w]-Omega.mat[s,v]*Omega.mat[u,w]-Omega.mat[s,w]*Omega.mat[u,v])*(sum(P.star[t*(ind1-1)+s,t*(ind1-1)+u]*P.star[t*(ind1-1)+v,t*(ind1-1)+w]))

    sigma.suvw.fa <-sigma.suvw.fa + Omega.mat[s,u]*Omega.mat[v,w]*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[1]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[2]-1)+w]})))
    sigma.svuw.fa <-sigma.svuw.fa + Omega.mat[s,v]*Omega.mat[u,w]*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[1]-1)+v,t*(x[2]-1)+w]})))
    sigma.swuv.fa <-sigma.swuv.fa + Omega.mat[s,w]*Omega.mat[u,v]*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[1]-1)+w]})))

  }  
  
  sum.fast   <- mu.fast  + sigma.suvw.fa + sigma.svuw.fa + sigma.swuv.fa
  
  sum.fast
}

mu.var <- function(n,t,s,u,v,w,frth.est,omega.est,P.star){
  rowNum <-  which(apply(frth.indices, 1, function(x) identical(x[1:4], c(s,u,v,w))))
  
  ind.seq <- 1:n
  
 (frth.est[rowNum]-omega.est[s,u]*omega.est[v,w]-omega.est[s,v]*omega.est[u,w]-omega.est[s,w]*omega.est[u,v])*sum(P.star[t*(i-1)+s,t*(i-1)+u]*P.star[t*(i-1)+v,t*(i-1)+w])
}

sigma.var <- function(n,t,s,u,v,w,omega.est,P.star){

  ind1 <- seq(1,n,by = 1)
  ind2 <- seq(1,n,by = 1)
  
  ind <- expand(data.frame(ind1,ind2), ind1,ind2)
  
  (sum(apply(ind,1,function(x){ (omega.est[s,u]*omega.est[v,w]*P.star[t*(x[1]-1)+s,t*(x[1]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[2]-1)+w]
    +omega.est[s,v]*omega.est[u,w]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[1]-1)+v,t*(x[2]-1)+w]
    +omega.est[s,w]*omega.est[v,w]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[1]-1)+w]) })))
}

varest <- function(n,t,frth.indices,frth.est,omega.est,P.star){
  
  omega.est <- matrix(omega.est,ncol=t,nrow=t)
  
  sum(apply(frth.indices,1,function(x){mu.var(n,t,x[1],x[2],x[3],x[4],frth.est,omega.est,P.star)+sigma.var(n,t,x[1],x[2],x[3],x[4],omega.est,P.star)}))
  
}


FastVarHomo <- function(t,mu,sig,P.star){
  
  ind1 <- seq(1,n,by = 1)
  ind2 <- seq(1,n,by = 1)
  
  ind <- expand(data.frame(ind1,ind2), ind1,ind2)
  
  mu.1 <- 0
  sig.1 <- 0
  sig.2 <- 0
  
  for(s in 1:t){
    tmp.mu <- (mu-3*sig^4)*(sum(P.star[t*(ind1-1)+s,t*(ind1-1)+s]*P.star[t*(ind1-1)+s,t*(ind1-1)+s]))
    
    mu.1 <- mu.1+tmp.mu
    for(u in 1:t){
      tmp.sig.1 <- sig^4*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[1]-1)+s]*P.star[t*(x[2]-1)+u,t*(x[2]-1)+u]})))
      tmp.sig.2 <- 2*sig^4*(sum(apply(ind,1,function(x){P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]})))
      
      sig.1 <- sig.1+tmp.sig.1
      sig.2 <- sig.2+tmp.sig.2
    }
  }
  
  return(list("whole" = mu.1+sig.1+sig.2, "mu" = mu.1,"sig.1" = sig.1,"sig.2" = sig.2))
}

## General Test Case

ols.stats <- function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  # calculate test statistics
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  # estimate the variance under the alt??
  #omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  #arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]
  
  #sigma.est.correction <- SecondErrEstimation(arP,omega[1])
  #mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  

  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)
  
  #Sigma.tr <-  diag(n)%x% Omega.tr.mat
  #Sigma.ar <-  diag(n)%x% Omega.ar.mat
  #Sigma.gr <-  diag(n)%x% Omega.gr.mat
  
  #mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  #mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  #mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))
  

  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))

  
  P.ar.we <- matrix(0,nrow=n*t,ncol=n*t)
  P.gr.we <-  matrix(0,nrow=t,ncol=t)
  
  Y.means <- matrix(0,nrow=t,ncol=t)
  P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
  P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)
  
  P.ar.chol <- matrix(0,nrow = n*t,ncol = n*t)
  P.gr.chol <- matrix(0,nrow=n*t,ncol=n*t)
  
  for(i in 1:dim(snd.index)[1]){
    diff <- abs(snd.index[i,1]-snd.index[i,2])
    
    tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
    tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
    tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
    
    tmp.ar.mat <- matrix(0,nrow = n*t,ncol = n*t)
    seq.1 <- seq(snd.index[i,1],n*t,by = t)
    seq.2 <- seq(snd.index[i,2],n*t,by = t)
    tmp.ar.mat[cbind(seq.1,seq.2)] <- (1/(n*t))*(1-ar^2)*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])
    
    P.ar.we <- P.ar.we + tmp.ar.mat
    P.gr.we[snd.index[i,1],snd.index[i,2]] <- t(ols.null)%*%Omega.gr.all[[i]]$P%*%ols.null
    Y.means[snd.index[i,1],snd.index[i,2]] <- 1/n*sum(ols.null[seq.1]*ols.null[seq.2])
    
    P.ar.corr.we <-  P.ar.corr.we + (1/(n*t))*(diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
    
    P.gr.corr.we <- P.gr.corr.we+(1/n)*Omega.gr.all[[i]]$P*tmp.sum
  
    P.ar.chol <- P.ar.chol +(1/(n*t))*(diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])
    P.gr.chol <- P.gr.chol+(1/n)*Omega.gr.all[[i]]$P
  }
  P.gr.corr.we <- P.gr.corr.we
  P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)
  
  P.ar.corr.we <- P.ar.corr.we
  P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)
  
  P.ar.fin <- t(diag(n*t)-P.null)%*%P.ar.we%*%(diag(n*t)-P.null)
  P.gr.fin <- t(diag(n*t)-P.null)%*%(diag(n) %x% P.gr.we)%*%(diag(n*t)-P.null)
  
  #Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.tr.target))
  #Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  #Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.gr.target))
  
  Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.tr.target)
  Wald.ols.ar.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.ar.corr.fin)/nrst)%*%Y)
  Wald.ols.gr.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.gr.corr.fin)/nrst)%*%Y)
  
  #Y.means <- diag(n) %x% Y.means
  
  #mean.ar.target.2 <- t(Y)%*%(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.ar.we%*%P.star))/nrst)%*%(diag(n*t)-P.null)%*%Y
  #mean.gr.target.2 <- sum(diag((diag(n) %x% P.gr.we/n)%*%(P.star)/nrst))
  
  
  #Wald.ols.ar.mat.2 <- nrst^(1/2)*(t(Y)%*%((P.star/nrst)-(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.ar.we%*%P.star))/nrst)%*%(diag(n*t)-P.null))%*%Y)
  #Wald.ols.gr.mat.2 <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.gr.target.2)
  
  ar.var <- nrst*varest(n,t,frth.indices,frth.ar,Omega.ar,((P.star-(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.ar.we%*%P.star))))%*%(diag(n*t)-P.null)/nrst))
  gr.var <- nrst*varest(n,t,frth.indices,frth.gr,Omega.gr,((P.star-P.gr.corr.fin)/nrst))
  
  Wald.ar.norm <- 1/ar.var^(1/2)*Wald.ols.ar.mat
  Wald.gr.norm <- 1/gr.var^(1/2)*Wald.ols.gr.mat
  
  return(c("sigma.err" = sigma.true-sigma.est.null,"mu.err" = mu.true-mu.est.null, 
            "Wald.ols.ar" = Wald.ols.ar,"wald.ar.mat" = Wald.ols.ar.mat,
           "Wald.ols.gr" = Wald.ols.gr,"wald.gr.mat" = Wald.ols.gr.mat,
           "Wald.ar.norm" = Wald.ar.norm,"Wald.gr.norm" = Wald.gr.norm))
  
}

ols.noNorm <- function(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  # calculate test statistics
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  # estimate the variance under the alt??
  #omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  #arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]
  
  #sigma.est.correction <- SecondErrEstimation(arP,omega[1])
  #mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
  sigma.est.null <- (n*t)/(n*t-1)*mean(ols.null^2)*(1-ar^2)
  mu.est.null <- (n*t)/(n*t-3)*Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  
  
  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  sigma.true <- mean(re(1000000)^2)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
  Omega.gr <- sapply(Omega.gr.all, "[[", 1)
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)
  
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  Sigma.ar <-  diag(n)%x% Omega.ar.mat
  Sigma.gr <-  diag(n)%x% Omega.gr.mat
  
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))
  
  Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.tr.target))
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.gr.target))
  
  return(c("Wald.ols.tr" = Wald.ols.tr,
           "Wald.ols.ar" = Wald.ols.ar,
           "Wald.ols.gr" = Wald.ols.gr))
  
}

nsim <- 1000

n <- 400
t <- 3
a <- 0
re <- rnorm

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt-P.null

start_time <- Sys.time()
ols.mc <- as.data.frame(t(replicate(nsim,ols.noNorm(n,t,a,W.alt,P.alt,P.null,P.star,W.null,re))))
end_time <- Sys.time()

end_time - start_time


mean(ols.mc$Wald.ols.tr)
var(ols.mc$Wald.ols.tr)

mean(ols.mc$Wald.ols.ar)
var(ols.mc$Wald.ols.ar)

mean(ols.mc$Wald.ols.gr)
var(ols.mc$Wald.ols.gr)

#####

own.boot <- function(data){
  index <- sample(1:n,n,replace=T)
  
  dat.tmp <- matrix(0,nrow = n*t,ncol = 1)
  for(i in 1:n){
    dat.tmp[((t*(i-1))+1):(t*i),] <- as.matrix(data[data$i == index[i],]$Y)
  }
  
  Y <- dat.tmp
  
  
  ar <- a.est(Y,t,W.null,W.alt)
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  # estimate the variance under the alt??
  #omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  #arP <- ols.null[seq(t,n*t,by = t)] - ar*ols.null[seq(1,(n*t-t+1),by = t)]
  
  #sigma.est.correction <- SecondErrEstimation(arP,omega[1])
  #mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  
  Sigma.ar <-  diag(n)%x% Omega.ar.mat
  
  mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  
  
  #MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  
  
  #P.ar.we <- matrix(0,nrow=n*t,ncol=n*t)
  
  #P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
  
  #snd.index <- expand.grid(c(1:t),c(1:t))
  #for(i in 1:dim(snd.index)[1]){
  #  diff <- abs(snd.index[i,1]-snd.index[i,2])
  #  
  #  tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
  #  tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
  #  tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
  #  
  #  tmp.ar.mat <- matrix(0,nrow = n*t,ncol = n*t)
  #  seq.1 <- seq(snd.index[i,1],n*t,by = t)
  #  seq.2 <- seq(snd.index[i,2],n*t,by = t)
  #  tmp.ar.mat[cbind(seq.1,seq.2)] <- (1/(n*t))*(1-ar^2)*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])
  #  
  #  P.ar.we <- P.ar.we + tmp.ar.mat
  #  
  #  P.ar.corr.we <-  P.ar.corr.we + (1/(n*t))*(diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
  #}
  #P.ar.corr.we <- P.ar.corr.we
  #P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)
  
  #P.ar.fin <- t(diag(n*t)-P.null)%*%P.ar.we%*%(diag(n*t)-P.null)
  
  #Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.tr.target)
  #Wald.ols.ar.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.ar.corr.fin)/nrst)%*%Y)
  #Wald.ols.gr.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.gr.corr.fin)/nrst)%*%Y)
  
  
  return(Wald.ols.ar^2)
  
}

own.boot.far <- function(data,ar){
  index <- sample(1:n,n,replace=T)
  
  dat.tmp <- matrix(0,nrow = n*t,ncol = 1)
  for(i in 1:n){
    dat.tmp[((t*(i-1))+1):(t*i),] <- as.matrix(data[data$i == index[i],]$Y)
  }
  
  Y <- dat.tmp
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  
  Sigma.ar <-  diag(n)%x% Omega.ar.mat
  
  mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  
  return(Wald.ols.ar^2)
  
}

own.boot.both <- function(data,ar.og,W.alt,W.null,P.alt,P.null,P.star){
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  index <- sample(1:n,n/2,replace=T)
  
  dat.tmp <- matrix(0,nrow = n/2*t,ncol = 1)
  for(i in 1:(n/2)){
    dat.tmp[((t*(i-1))+1):(t*i),] <- as.matrix(data[data$i == index[i],]$Y)
  }
  
  Y <- dat.tmp
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  ar <- a.est(Y,t,W.null,W.alt)
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  sigma.est.null.og <- mean(ols.null^2)*(1-ar.og^2)
  mu.est.null.og <- Fourth.Recover(ols.null,sigma.est.null,ar.og,1,1,1,1)
  
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  Omega.ar.og <- sigma.est.null.og*array(VarCov(t,ar.og))
  
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  frth.ar.og <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null.og,mu.est.null.og,ar.og)))})
  
  Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
  Omega.ar.mat.og <- matrix(Omega.ar.og,nrow=t,ncol=t)
  
  Sigma.ar <-  diag(n/2)%x% Omega.ar.mat
  Sigma.ar.og <-  diag(n/2)%x% Omega.ar.mat.og
  
  mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
  
  mean.ar.target.og <- sum(diag(Sigma.ar.og%*%(P.star)/nrst))
  
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
  Wald.ols.ar.og <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target.og))
  
  
  return(list("var.mean" = Wald.ols.ar, "var.var" = Wald.ols.ar^2, "ogar.mean" = Wald.ols.ar.og,"ogar.var" = Wald.ols.ar.og^2))
}


boot.sim <- function(nsim){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  data <- data.frame("i" = rep(1:n, each = t), "t" = rep(1:t,n),Y)
  
  W.alt <- diag(n/2) %x% rep.int(1,t)
  W.null <- matrix(1,nrow = n/2*t, ncol = 1)
  P.alt <- P(W.alt)
  P.null <- P(W.null)
  P.star <- P.alt-P.null
  
  boot.rslt <- replicate(nsim, own.boot.both(data,ar,W.alt,W.null,P.alt,P.null,P.star))
  boot.rslt <- matrix(unlist(t(boot.rslt)),ncol = 4,nrow =nsim)
  colMeans(boot.rslt)
}

nsim <- 100
test <- list()


for(i in 1:nsim){
  test[[i]] <- boot.sim(nsim)
}
test.mat <- matrix(unlist(test),ncol = 4,nrow = 49,byrow = T)

#####

# calculate test statistics
nobs <- length(Y)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)


# true moments
snd.index <- expand.grid(c(1:t),c(1:t))
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
sigma.true <- mean(re(10000000)^2)
mu.true <- mean(re(10000000)^4)
MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})


# estimate null and alt equations for OLS
ols.alt <- Y - crossprod(P.alt,Y)
ols.null <- Y - crossprod(P.null, Y)

sigma.est.null <- mean(ols.null^2)*(1-ar^2)
mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)



# second moment ar
Omega.ar <- sigma.est.null*array(VarCov(t,ar))

# second moments group
Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,t,x[1],x[2])}))
Omega.gr <- sapply(Omega.gr.all, "[[", 1)

# calculate fourth moments

# Fourth moments ar
frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})

# fourth moments group
frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))

Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
Omega.ar.mat <- matrix(Omega.ar,nrow=t,ncol=t)
Omega.gr.mat <- matrix(Omega.gr,nrow=t,ncol=t)

Sigma.tr <-  diag(n)%x% Omega.tr.mat
Sigma.ar <-  diag(n)%x% Omega.ar.mat
Sigma.gr <-  diag(n)%x% Omega.gr.mat

mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))


MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))

P.ar.we <- matrix(0,nrow=n*t,ncol=n*t)
P.gr.we <-  matrix(0,nrow=t,ncol=t)

P.a.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
P.ar.corr.we <- matrix(0,nrow=n*t,ncol=n*t)
P.gr.corr.we <-  matrix(0,nrow=n*t,ncol=n*t)

for(i in 1:dim(snd.index)[1]){
  diff <- abs(snd.index[i,1]-snd.index[i,2])
  
  tmp.ind.1 <- seq(snd.index[i,1],n*t,by=t)
  tmp.ind.2 <- seq(snd.index[i,2],n*t,by=t)
  tmp.sum <- sum(P.star[cbind(tmp.ind.1,tmp.ind.2)])
  
  tmp.ar.mat <- matrix(0,nrow = n*t,ncol = n*t)
  seq.1 <- seq(snd.index[i,1],n*t,by = t)
  seq.2 <- seq(snd.index[i,2],n*t,by = t)
  tmp.ar.mat[cbind(seq.1,seq.2)] <- (1/(n*t))*(1-ar^2)*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])
  
  P.ar.we <- P.ar.we + tmp.ar.mat
  P.gr.we[snd.index[i,1],snd.index[i,2]] <- t(ols.null)%*%Omega.gr.all[[i]]$P%*%ols.null
  P.a.corr.we <- P.ar.corr.we + (1/(n*t))*(diag(n*t)*(1-a^2))*sum(MA.true[1:(length(MA)-diff)]*MA.true[(1+diff):length(MA.true)])*tmp.sum
  P.ar.corr.we <-  P.ar.corr.we + (1/(n*t))*(diag(n*t)*(1-ar^2))*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)])*tmp.sum
  P.gr.corr.we <- P.gr.corr.we+(1/n)*Omega.gr.all[[i]]$P*tmp.sum

}
P.gr.corr.we <- P.gr.corr.we
P.gr.corr.fin <- t(diag(n*t)-P.null)%*%P.gr.corr.we%*%(diag(n*t)-P.null)

P.ar.corr.we <- P.ar.corr.we
P.ar.corr.fin <- t(diag(n*t)-P.null)%*%P.ar.corr.we%*%(diag(n*t)-P.null)

P.a.corr.fin <- t(diag(n*t)-P.null)%*%P.a.corr.we%*%(diag(n*t)-P.null)

P.ar.fin <- t(diag(n*t)-P.null)%*%P.ar.we%*%(diag(n*t)-P.null)
P.gr.fin <- t(diag(n*t)-P.null)%*%(diag(n) %x% P.gr.we)%*%(diag(n*t)-P.null)
P.gr.we <- (diag(n) %x% P.gr.we)

Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.tr.target))
Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.gr.target))

Wald.ols.tr.mat <- nrst^(1/2)*(t(Y)%*%(P.star/nrst)%*%Y-mean.tr.target)


Wald.ols.ar.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.ar.corr.fin)/nrst)%*%Y)
Wald.ols.ar.mat.2 <- nrst^(1/2)*(t(Y)%*%((P.star/nrst)-(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.ar.we%*%P.star))/nrst)%*%(diag(n*t)-P.null))%*%Y)

Wald.ols.gr.mat <- nrst^(1/2)*(t(Y)%*%((P.star-P.gr.corr.fin)/nrst)%*%Y)
Wald.ols.gr.mat.2 <- nrst^(1/2)*(t(Y)%*%((P.star/nrst)-(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.gr.we%*%P.star))/nrst)%*%(diag(n*t)-P.null))%*%Y)

Var.tr <- nrst*(varest(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-1)
Var.ar <- nrst*varest(n,t,frth.indices,frth.true,Omega.true,((P.star-(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.ar.we%*%P.star))))%*%(diag(n*t)-P.null)/nrst))
Var.gr <- nrst*varest(n,t,frth.indices,frth.true,Omega.true,((P.star-P.gr.corr.fin)/nrst))
Var.a <- nrst*varest(n,t,frth.indices,frth.true,Omega.true,((P.star-P.a.corr.fin)/nrst))
Var.ar.ar <- nrst*varest(n,t,frth.indices,frth.ar,Omega.ar,((P.star-(diag(n*t)-P.null)%*%(diag(n*t)*sum(diag(P.ar.we%*%P.star))))%*%(diag(n*t)-P.null)/nrst))
Var.gr.gr <- nrst*varest(n,t,frth.indices,frth.gr,Omega.gr,((P.star-P.gr.corr.fin)/nrst))

save.image("testCode.Rdata")
