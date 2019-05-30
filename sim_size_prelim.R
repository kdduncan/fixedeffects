set.seed(50014)
setwd("~/papers/fixedeffects_reset")
require(aod)
require(lmtest)
require(sandwich)
require(matrixcalc)
#detach("package:ggmap",unload = TRUE)

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

## additional functions

### General Functions ###
ind.mse <- function(x){
  return((x[1]-x[2])^{2})
}
ind.mse.pair <- function(x){
  return(x[1]*x[2])
}
ind.fourth <- function(x){
  return((x[1]-x[2])^{4})
}
inverse <- function (f, lower = -.99, upper = .99) {
  function (y) uniroot((function (x) f(x) - y), lower = lower, upper = upper)[1]
}
expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)
ExpValueAR.input <- ExpValueAR(t,Z)
quickKron <- function(t,x){
  mat <- matrix(0,nrow = dim(z.mat)[2]*t,ncol = dim(z.mat)[2])
  for(i in 1:dim(z.mat)[2]){
    mat[(t*(i-1)+1):((t*(i-1)+t)),i] <- z.mat[,i]
  }
  return(mat)
}
expInverse <- inverse(function (x) ExpValueAR.input(x), -.99, .99)
Second <- function(sigmasq,t,a){
  indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  apply(indices,1,function(x){a.fast.single(sigmasq,t,x[1],x[2],MA)})
}

# indexing accepting functions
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

# note F.fgls can be the same for both the FGLS and GLS version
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


re2 <- function(n) rexp(n) - 1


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

OwnPSum <- function(Omega.true,i,n,p,t,s,u,v,P.star){
  
  sum <- 0
  for(j in 1:n){
    sum <- sum +P.star[p*(i-1)+t,p*(i-1)+s]*P.star[p*(j-1)+u,p*(j-1)+v]
  }
  
  sum <- sum - P.star[p*(i-1)+t,p*(i-1)+s]*P.star[p*(i-1)+u,p*(i-1)+v]
  
  sum
}

CrossPSum <- function(Omega.true,i,n,p,t,s,u,v,P.star){
  
  sum <- 0
  for(j in 1:n){
    sum <- sum +P.star[u*(i-1)+t,p*(j-1)+s]*P.star[p*(i-1)+u,p*(j-1)+v]
  }
  
  sum <- sum - P.star[p*(i-1)+t,p*(i-1)+s]*P.star[p*(i-1)+u,p*(i-1)+v]
  
  
  sum
}P.star

DoubleSum <- function(sig,t,P.star){
  
  len <- sqrt(length(sig))
  Omega.mat <- matrix(sig,nrow = len, ncol = len)
  frth.index <- expand.grid(c(1:len),c(1:len),c(1:len),c(1:len))
  frth.index$sum <- 0
  
  for(i in 1:dim(frth.index)[1]){
        frth.index$sum[i] <- (Omega.mat[frth.index[i,1],frth.index[i,2]]*Omega.mat[frth.index[i,3],frth.index[i,4]]*n*OwnPSum(sig,1,n,t,frth.index[i,1],frth.index[i,2],frth.index[i,3],frth.index[i,4],P.star)
                             +Omega.mat[frth.index[i,1],frth.index[i,3]]*Omega.mat[frth.index[i,2],frth.index[i,4]]*n*CrossPSum(sig,1,n,t,frth.index[i,1],frth.index[i,3],frth.index[i,2],frth.index[i,4],P.star)
                             +Omega.mat[frth.index[i,1],frth.index[i,4]]*Omega.mat[frth.index[i,2],frth.index[i,3]]*n*CrossPSum(sig,1,n,t,frth.index[i,1],frth.index[i,4],frth.index[i,2],frth.index[i,3],P.star))
  }
  
  frth.index$sum
}

Inside <- function(i,j,t,){
  
}
SlowOffDiag <- function(mu,sig,n,t,P.star){
  sum <- 0
  Omega <- matrix(sig,nrow = t,ncol = t)
  
  for(i in 1:n){
    for(j in 1:n){
      for(s in 1:t){
        for(u in 1:t){
          for(v in 1:t){
            for(w in 1:t){
              tmp <- (P.star[i*(t-1)+s,j*(t-1)+u]*P.star[i*(t-1)+v,j*(t-1)+w])
              #+P.star[i*(t-1)+s,j*(t-1)+v]*P.star[i*(t-1)+u,j*(t-1)+w]+P.star[i*(t-1)+s,j*(t-1)+w]*P.star[i*(t-1)+u,j*(t-1)+v])
              #tmp <- (Omega[s,u]*Omega[v,w]*P.star[i*(t-1)+s,j*(t-1)+u]*P.star[i*(t-1)+v,j*(t-1)+w]
              #+Omega[s,v]*Omega[u,w]*P.star[i*(t-1)+s,j*(t-1)+v]*P.star[i*(t-1)+u,j*(t-1)+w]
              #+Omega[s,w]*Omega[u,v]*P.star[i*(t-1)+s,j*(t-1)+w]*P.star[i*(t-1)+u,j*(t-1)+v])
              
              sum <- sum +ifelse(j != i,tmp,0)
            }
          }
        }
      }
    }
  }
  
  sum
}

SlowOffDiag <- function(mu,sig,n,t,P.star){
  sum <- 0
  Omega <- matrix(sig,nrow = t,ncol = t)
  
  for(i in 1:(n*t)){
    for(j in 1:(n*t)){
      for(k in 1:(n*t)){
        tmp <- (P.star[i,j]*P.star[j,k])
        #tmp <- (Omega[s,u]*Omega[v,w]*P.star[i*(t-1)+s,j*(t-1)+u]*P.star[i*(t-1)+v,j*(t-1)+w]
        #+Omega[s,v]*Omega[u,w]*P.star[i*(t-1)+s,j*(t-1)+v]*P.star[i*(t-1)+u,j*(t-1)+w]
        #+Omega[s,w]*Omega[u,v]*P.star[i*(t-1)+s,j*(t-1)+w]*P.star[i*(t-1)+u,j*(t-1)+v])
        
        sum <- sum + tmp #ifelse(j != i,tmp,0)        
      }

        }
      }
  
  sum
}

FastVar <- function(mu,sig,n,t,P.star){

 1/n^2*(sum(mu)*1/t^2+sum(DoubleSum(sig,P.star))) 
}

EasyVar <- function(mu,sig,n,t,P.star){
  frth.index <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  frth.index$mu <- mu
  frth.index$doubleSum <- DoubleSum(sig,P.star)
  frth.index$crossP <- apply(frth.index[,1:4],MARGIN = 1, function(x){P.star[x[1],x[2]]*P.star[x[3],x[4]]})
  
  1/n^2*((sum(frth.index$mu*n*frth.index$crossP)+sum(frth.index$doubleSum)))
}


ols.stats <- function(n,t,a,W.alt,P.alt,P.null,W.null,re){
  ar <- NA
  
  # create a data set where you can invert to solve for $\alpha$
  # solve for $\alpha$ using AR assumptions
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  P.star <- P.null-1/(t-1)*(diag(n*t)-P.alt)
  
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
  
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  
  
  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr <- rowMeans(replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.ind(ols.null,t,x[1],x[2])})))
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(1,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  
  # calculate test statistics
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # compute final test statistics
  Wald.ols.raw <-(nrst/EasyVar(frth.true,Omega.true,n,t,P.star))^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.true)/t)-1)

  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.ar)/t)-1)
  
  Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.gr)/t)-1)
  
  ar.var <-EasyVar(frth.ar,Omega.ar,n,t,P.star)
  gr.var <-EasyVar(frth.gr,Omega.gr,n,t,P.star)
  
  Wald.ar.norm <-  (nrst/ar.var)^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.ar)/t)-1)
  
  Wald.gr.norm <-  (nrst/gr.var)^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.gr)/t)-1)
  # compute variances
  
  #Sigma <- Omega.true %x% diag(n)
  #sum.true <- nrst^(1/2)*((nrst)^{-1}*t(Y)%*%P.alt%*%Y/(sum(Omega.true)/t)-1)
  # ols.ar
  #ols.ar.var <- EasyVar2(frth.ar,Omega.ar,n,t)/nrst
  # ols.gr
  #ols.gr.var <- EasyVar2(frth.gr,Omega.gr,n,t)/nrst
  
  #ols.true.var <- EasyVar2(frth.true,Omega.true,n,t)/nrst
  # gls.ar
  #gls.ar.var <- 2+
  # gls.gr
  #gls.gr.var <- 2
  
  
  #Omega.gr.er <- Omega.true-Omega.gr
  #Omega.ar.er <- Omega.true-Omega.ar
  #Frth.gr.er <- frth.true-frth.gr
  #Frth.ar.er <- frth.true-frth.ar
  
  
  #return(c(r.prob= pnorm(F.test,lower.tail = FALSE)))
  
  return(c("Wald.ols.raw" = Wald.ols.raw,"Wald.ols.ar" = Wald.ols.ar,"Wald.ols.gr" = Wald.ols.gr,"ar.norm" = Wald.ar.norm,"gr.norm" = Wald.gr.norm))
  
}
ols.nonnorm.stats <- function(n,t,a,W.alt,P.alt,P.null,W.null,re){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  # estimate null and alt equations for OLS
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  # estimate population parameters
  sigma.est.null <- mean(ols.null^2)*(1-ar^2)
  mu.est.null <- Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)
  
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  
  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # calculate test statistics
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  
  P.star <- P.null-1/(t-1)*(diag(n*t)-P.alt)
  
  
  # compute final test statistics
  Wald.ols.raw <-(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst)))
  
  return(c("Wald.ols.raw" = Wald.ols.raw))
  
}

all.stats.complete <- function(n,t,a,W.alt,W.null,re){
  ar <- NA
  
  # create a data set where you can invert to solve for $\alpha$
  # solve for $\alpha$ using AR assumptions
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }
  
  
  P.alt <- P(W.alt)
  P.null <- P(W.null)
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
  
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  
  
  # Estimate Second Moments
  snd.index <- expand.grid(c(1:t),c(1:t))
  
  MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})
  
  # second moment ar
  Omega.ar <- sigma.est.null*array(VarCov(t,ar))
  
  # second moments group
  Omega.gr <- rowMeans(replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.ind(ols.null,t,x[1],x[2])})))
  
  # calculate fourth moments
  frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  mu.true <- mean(re(1000000)^4)
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  # Fourth moments ar
  frth.ar <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est.null,mu.est.null,ar)))})
  
  
  # fourth moments group
  frth.gr <- rowMeans(replicate(100,apply(frth.indices, MARGIN = 1, function(x){frth.boot.ind(ols.null,t,x[1],x[2],x[3],x[4])})))
  
  
  # calculate test statistics
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # GLS
  C.gls <- diag(n) %x% chol(solve(sigma.est.null*VarCov(t,a)))
  
  P.alt.gls <- P(C.gls%*%W.alt)
  P.null.gls <- P(C.gls%*%W.null)
  Y.gls <- crossprod(C.gls,Y)
  
  gls.null.gls <- Y.gls - crossprod(P.null.gls, Y.gls)
  gls.alt.gls  <- Y.gls - crossprod(P.alt.gls,  Y.gls)
  
  # FGLS ar
  C.ar.fgls <- diag(n) %x% chol(solve(sigma.est.null*VarCov(t,ar)))
  
  P.alt.ar <- P(C.ar.fgls%*%W.alt)
  P.null.ar <- P(C.ar.fgls%*%W.null)
  Y.ar <- crossprod(C.ar.fgls,Y)
  
  gls.null.ar <- Y.ar - crossprod(P.null.ar, Y.ar)
  gls.alt.ar  <- Y.ar - crossprod(P.alt.ar,  Y.ar)
  
  # GLS gr
  C.gr <- diag(n) %x% chol(solve(matrix(Omega.gr,nrow = t, ncol = t,byrow = T)))
  
  P.alt.gr <- P(C.gr%*%W.alt)
  P.null.gr <- P(C.gr%*%W.null)
  Y.gr <- crossprod(C.gr,Y)
  gls.null.gr <- Y.gr - crossprod(P.null.gr, Y.gr)
  gls.alt.gr  <- Y.gr - crossprod(P.alt.gr,  Y.gr)
  
  
  # compute final test statistics
  Wald.ols.raw <-nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.true)/t)-1)
  
  Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.ar)/t)-1)
  
  Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))/(sum(Omega.gr)/t)-1)
  
  Wald.gls <- nrst^(1/2)*(drop(((crossprod(gls.null.gls) - crossprod(gls.alt.gls))/nrst))-1)
  
  Wald.gls.ar <- nrst^(1/2)*(drop(((crossprod(gls.null.ar) - crossprod(gls.alt.ar))/nrst))-1)
  
  Wald.gls.gr <- nrst^(1/2)*(drop(((crossprod(gls.null.gr) - crossprod(gls.alt.gr))/nrst))-1)
  
  F <- F.fgls(Y,ols.null,t,ar,W.null,W.alt,P.alt)
  # compute variances
  
  #Sigma <- Omega.true %x% diag(n)
  sum.true <- nrst^(1/2)*((nrst)^{-1}*t(Y)%*%P.alt%*%Y/(sum(Omega.true)/t)-1)
  # ols.ar
  ols.ar.var <- 2+EasyVar2(frth.ar,Omega.ar,n,t)/nrst
  # ols.gr
  ols.gr.var <- 2+EasyVar2(frth.gr,Omega.gr,n,t)/nrst
  
  ols.true.var <- 2+EasyVar2(frth.true,Omega.true,n,t)/nrst
  # gls.ar
  #gls.ar.var <- 2+
  # gls.gr
  #gls.gr.var <- 2


  Omega.gr.er <- Omega.true-Omega.gr
  Omega.ar.er <- Omega.true-Omega.ar
  Frth.gr.er <- frth.true-frth.gr
  Frth.ar.er <- frth.true-frth.ar
  
  
  #return(c(r.prob= pnorm(F.test,lower.tail = FALSE)))
  
  return(c("Sum.true" = sum.true,"F.fgls" = F,"Wald.gls" = Wald.gls, "Wald.fgls.ar" = Wald.gls.ar,"Wald.fgls.gr" = Wald.gls.gr,
           "Wald.ols.ar" = Wald.ols.ar, "Wald.ols.gr" = Wald.ols.gr,"Wald.ols.raw" = Wald.ols.raw,
           "Wald.ols.ar.norm"=Wald.ols.ar/sqrt(ols.ar.var),"Wald.ols.gr.norm"=Wald.ols.gr/sqrt(ols.ar.var),
           "Wald.ols.raw.norm" = Wald.ols.raw/ols.true.var))
}

n <- 100
t <- 3

re <- rnorm
#re <- function(n){rt(n,8)}
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
#P.star <- P.null-1/(t-1)*(diag(n*t)-P.alt)

P.star <- P.alt-P.null

# Estimate Second Moments
snd.index <- expand.grid(c(1:t),c(1:t))
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))

## MC
nsim <- 5000


a <- 0
MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
sigma.true <- mean(re(1000000)^2)
mu.true <- mean(re(1000000)^4)
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})

frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})

R <- rep(1,n)
left <- t(R%*%solve(t(W.alt)%*%W.alt)%*%t(W.alt))
Omega.mat <- diag(n) %x%matrix(Omega.true,nrow = t,ncol = t)
mid <- solve(R%*%solve(t(W.alt)%*%W.alt)%*%t(W.alt)%*%(diag(n) %x% matrix(Omega.true,nrow = t,ncol = t))%*%W.alt%*%t(R%*%solve(t(W.alt)%*%W.alt)))
right <- R%*%solve(t(W.alt)%*%W.alt)%*%t(W.alt)
P.wich <- left%*%mid%*%right

EasyVar(frth.true,Omega.true,n,t,P.null)
n*EasyVar(frth.true,Omega.true,n,t,P.null)

EasyVar(frth.true,Omega.true,n,t,P.star)
n*EasyVar(frth.true,Omega.true,n,t,P.star)

EasyVar(frth.true,Omega.true,n,t,P.wich)
n*EasyVar(frth.true,Omega.true,n,t,P.wich)

FastVar(frth.true,Omega.true,n,t,P.null)
n*FastVar(frth.true,Omega.true,n,t,P.null)

FastVar(frth.true,Omega.true,n,t,P.star)
n*FastVar(frth.true,Omega.true,n,t,P.star)

FastVar(frth.true,Omega.true,n,t,P.wich)
n*FastVar(frth.true,Omega.true,n,t,P.wich)

OwnPSum(Omega.true,1,n,t,1,1,1,1,P.null)

CrossPSum(Omega.true,1,n,t,1,1,1,1,P.null)
  
  
ols.nonnorm.mc <- as.data.frame(t(replicate(nsim,ols.nonnorm.stats(n,t,a,W.alt,P.alt,P.null,W.null,re))))

var(unlist(ols.nonnorm.mc))
var(n^(1/2)*unlist(ols.nonnorm.mc))



ols.nonnorm.mc.2 <- as.data.frame(t(replicate(nsim,ols.nonnorm.stats(n,t,0.5,W.alt,P.alt,P.null,W.null,re))))

a <- 0.5
MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
sigma.true <- mean(re(1000000)^2)
mu.true <- mean(re(1000000)^4)
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})

R <- rep(1,n)
left <- t(R%*%solve(t(W.alt)%*%W.alt)%*%t(W.alt))
mid <- solve(R%*%solve(t(W.alt)%*%W.alt)%*%t(W.alt)%*%(diag(n) %x% matrix(Omega.true,nrow = t,ncol = t))%*%W.alt%*%t(R%*%solve(t(W.alt)%*%W.alt)))
right <- R%*%solve(t(W.alt)%*%W.alt)%*%t(W.alt)
P.star <- left%*%mid%*%right

EasyVar(frth.true,Omega.true,n,t,P.null)
FastVar(frth.true,Omega.true,n,t,P.null)
var(unlist(ols.nonnorm.mc.2))
var(n^(1/2)*unlist(ols.nonnorm.mc.2))

ols.mc <- as.data.frame(t(replicate(nsim,ols.stats(n,t,a,W.alt,P.alt,P.null,W.null,re))))
ols.mc.2 <- as.data.frame(t(replicate(nsim,ols.stats(n,t,.5,W.alt,P.alt,P.null,W.null,re))))

save.image(file="olsHist.Rdata")


#frth.true - DoubleSum(Omega.true)





test <- 1/n^(3/2)*diag(n) %x% matrix(Omega.true,nrow = t,ncol = t)%*%P.star

### MC

unlist(ols.mc)




#####
png("SSESubsampleSEcondMomentsGR250.png")
plot(density(sim.250$Omega.gr.sse),main = "Sum of Square Errors Second Moments for Subsample Estimator \n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

png("SSESubsampleSEcondMomentsAR250.png")
plot(density(sim.250$Omega.ar.sse),main = "Sum of Square Errors Second Moments for Structural Estimator\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

png("AsymDist250-3-3-Ffgls.png")
plot(density(sim.250$F.fgls),main = "Asymp Distribution F FGLS\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

png("AsymDist250-3-3-waldgls.png")
plot(density(sim.250$Wald.gls),main = "Asymp Distribution GLS\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()


png("AsymDist250-3-3-waldfglsar.png")
plot(density(sim.250$Wald.fgls.ar),main = "Asymp Distribution FGLS structural\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

png("AsymDist250-3-3-waldfglsgr.png")
plot(density(sim.250$Wald.fgls.gr),main = "Asymp Distribution FGLS group estimator\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

png("AsymDist250-3-3-waldfolsar.png")
plot(density(sim.250$Wald.ols.ar),main = "Asymp Distribution OLS structural\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

png("AsymDist250-3-3-waldfolsgr.png")
plot(density(sim.250$Wald.ols.gr),main = "Asymp Distribution OLS group estimator\n n = 250, t= 3, a = 0.3, er = cent exp")
dev.off()

n <- 500
t <- 3
a <- 0.3
re <-  function(n){rt(n,8)}
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
sim.500 <- replicate(2500,all.stats.complete(n,t,a,W.alt,W.null,re))
sim.500 <- as.data.frame(t(sim.500))

#png("SSESubsampleSEcondMomentsGR500.png")
#plot(density(sim.500$[1,]),main = "Sum of Square Errors Second Moments for Subsample Estimator\n n = 500, t= 3, a = 0.3, er =  rt(8)")
#dev.off()

#png("SSESubsampleSEcondMomentsAR500.png")
#plot(density(sim.500[2,]),main = "Sum of Square Errors Second Moments for Structural Estimator\n n = 500, t= 3, a = 0.3, er =  rt(8)")
#dev.off()

png("AsymDist500-3-3-waldgls.png")
plot(density(sim.500$Wald.gls),main = "Asymp Distribution GLS\n n = 500, t= 3, a = 0.3, er = rt(8)")
dev.off()


png("AsymDist500-3-3-waldfglsar.png")
plot(density(sim.500$Wald.fgls.ar),main = "Asymp Distribution FGLS structural\n n = 500, t= 3, a = 0.3, er = rt(8)")
dev.off()

png("AsymDist500-3-3-waldfglsgr.png")
plot(density(sim.500$Wald.fgls.gr),main = "Asymp Distribution FGLS group estimator\n n = 500, t= 3, a = 0.3, er = rt(8)")
dev.off()

png("AsymDist500-3-3-waldfolsar.png")
plot(density(sim.500$Wald.ols.ar),main = "Asymp Distribution OLS structural\n n = 500, t= 3, a = 0.3, er = rt(8)")
dev.off()

png("AsymDist500-3-3-waldfolsgr.png")
plot(density(sim.500$Wald.ols.gr),main = "Asymp Distribution OLS group estimator\n n = 500, t= 3, a = 0.3, er = rt(8)")
dev.off()

png("AsymDist500-3-3-Ffgls.png")
plot(density(sim.500$F.fgls),main = "Asymp Distribution OLS group estimator\n n = 500, t= 3, a = 0.3, er = rt(8)")
dev.off()

save.image(file="rt.Rdata")
save(sim.500,file = "sim_500_rt_all.Rdata")

mcdesign <- expand.grid(n = c(250),
                        t = 3,
                        e = c("rt","re2"),
                        edf = c(8,25),
                        a = c(-.1,.8),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)


domc <- function(mcdesign, nsim, size = 0.025) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- mean(with(mcdesign[i,], replicate(nsim, {
      W.alt <- diag(n) %x% rep.int(1,t)
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      all.stats.complete(n,t,a,W.alt,W.null,re)
    })) < size)
    data.frame(mcdesign[i,], r.prob = simavg, row.names = seq_along(simavg))
  }))}

nsim <- 10

mc.test <- domc(mcdesign,nsim)


#################
### MC DESIGN ###
#################

# design matrix
mcdesign <- expand.grid(n = c(250,1000),
                        t = 3,
                        e = c("rt","re2"),
                        edf = c(8,25),
                        a = c(-.1,.5,.8),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

#####
# accurately calculate \sigma_{\eta}^{2} and \mu_{4,\eta} under a variety of DGPs
####
moments.accuracy <- function(n,t,a,re,snd.true,frth.true,W.alt,W.null){
  ar <- NA
  
  while(is.na(ar)){
    Y <- dataGen(n,t,a,re)[,1]
    ar <- a.est(Y,t,W.null,W.alt)
  }

  # construct OLS estimator for $\alpha$
  omega <- OmegaCalcSymmetric(n,t,ar,P(W.alt))
  
  err.ols <- Y-crossprod(P(W.alt),Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  c("second moments" = Snd-snd.true, "fourth moments" = Frth-frth.true)
}

mommc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      W.alt <- diag(n) %x% rep.int(1,t)
      W.null <- matrix(1,nrow = n*t, ncol = 1)
      P.alt <- P(W.alt)
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      snd.true <- mean(re(10000)^2)
      frth.true <- mean(re(10000)^4)
      moments.accuracy(n,t,a,re,snd.true,frth.true,W.alt,W.null)
    })))
    data.frame(mcdesign[i,], stat = names(simavg), error = simavg, row.names = seq_along(simavg))
  }))
}

nsim <- 1000
n <- 1000
t <- 3
a <- 0
re <- re2
snd.true <- mean(re2(10000)^2)
frth.true <- mean(re2(10000)^4)
W.alt <- diag(n) %x% rep(1,t)
W.null <- matrix(1,nrow = n*t)
mom.rep <- replicate(10,moments.accuracy(n,t,a,re,snd.true,frth.true,W.alt,W.null))



## fourth moments are still off for my estimators ?!?! what's going on.

snd.est <- function(Y,s,t,L){
  n <- length(Y)/L
  seq.1 <- seq(s,n*(L-1)+s,by = L)
  seq.2 <- seq(t,n*(L-1)+t,by=L)
  
  return(mean(Y[seq.1]*Y[seq.2]))
}
frth.est <- function(Y,s,t,u,v,L){
  n <- length(Y)/L
  seq.1 <- seq(s,n*(L-1)+s,by = L)
  seq.2 <- seq(t,n*(L-1)+t,by=L)
  seq.3 <- seq(u,n*(L-1)+u,by=L)
  seq.4 <- seq(v,n*(L-1)+v,by=L)
  
  return(mean(Y[seq.1]*Y[seq.2]*Y[seq.3]*Y[seq.4]))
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

# calculate F/Wald tests



# chi sq convergence
plot(density(1/sqrt(2)*(rchisq(50000,1)-1)), main = "Convergence of Centered Chi Sq to Normal", xlim = c(-6,6))
lines(density(1/sqrt(2*3)*(rchisq(50000,3)-3)),col = "2")
lines(density(1/sqrt(2*10)*(rchisq(50000,10)-10)),col = "3")
lines(density(1/sqrt(2*30)*(rchisq(50000,30)-30)),col = "4")
lines(density(1/sqrt(2*75)*(rchisq(50000,75)-75)),col = "5")
lines(density(rnorm(50000)), col = "6")
legend("topleft", legend = c("1","3","10","30","75","Normal"), col=1:6, pch=1)

save(list = ls(all.names = TRUE), file = "5000GLS.RData", envir = .GlobalEnv)

#####



F.boot.fgls <- function(Y,t,W.alt,W.null){
  nobs <- length(Y)
  n <- nobs/t
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  reg.alt <-lm(Y ~ W.alt - 1)
  reg.null <- lm(Y~W.null-1)
  
  snd <- expand.grid(c(1:t),c(1:t))
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  

  C <- diag(n) %x% chol(solve(matrix(snd.boot.est,nrow = t, ncol = t)))
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  # variance here is a bit more complciated
  A.s <- P.null+d*P.alt-d
  K <- c(1:dim(indices)[1])
  
  sndM <- expand.grid(c(1:t),c(1:t))
  diagSum <- 0
  for(i in 1:dim(sndM)[1]){
    diagSum <- diagSum+ A.s[sndM[i,1],sndM[i,1]]*A.s[sndM[i,2],sndM[i,2]]
  }
  diagSum <- n*diagSum
  
  for(i in 1:dim(indices)[1]){
    sq.1 <- seq(indices[i,1],(n-1)*t+indices[i,1], by = t)
    sq.2 <- seq(indices[i,2],(n-1)*t+indices[i,2], by = t)
    sq.3 <- seq(indices[i,3],(n-1)*t+indices[i,3], by = t)
    sq.4 <- seq(indices[i,4],(n-1)*t+indices[i,4], by = t)
    
    A.ts <- A.s[c(sq.1,sq.2)]
    A.uv <- A.s[c(sq.3,sq.4)]
    
    K[i] <- 0
    # I think this is wrong? I think I'm missing the sums.
    for(j in 1:dim(indices)[1]){
      K[i] <- K[i]+(frth.boot.est[j]*C[indices[i,1],indices[j,1]]*C[indices[i,2],indices[j,2]]*C[indices[i,3],indices[j,3]]*C[indices[i,4],indices[j,4]])*sum(A.s[cbind(sq.1,sq.2)]*A.s[cbind(sq.3,sq.4)])
    }
  }
  
  statVar <- nrst^{-1}*sum(K)-nrst^{-1}*(diagSum+2*sum((diag(n) %x% matrix(1,nrow = t, ncol = t))*A.s^2))+2*(1+d)
  return(sqrt(nrst/statVar)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
wald.test <- function(Y,t,a,C,W.alt){
  n <- length(Y)/t
  var <- t(W.alt)%*%solve(diag(n) %x% VarCov(t,a))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  return(sqrt(2*n)^{-1}*(W-n))
}
wald.fgls <- function(Y,t,W.null,W.alt,P.alt){
  
  n <- length(Y)/t
  
  # construct OLS estimator for $\alpha$
  ar <- a.est(Y,t,W.alt,W.null)
  reg.null <- lm(Y ~ W.null-1)
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.ols <- Y-crossprod(P.alt,Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  C <- diag(n) %x% chol(solve(Snd*VarCov(t,ar)))
  
  var <- t(W.alt)%*%solve(diag(n) %x% (Snd*VarCov(t,ar)))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  return(sqrt(2*n)^{-1}*(W-n))
}
wald.boot <- function(Y,t,W.alt,W.null){
  n <- length(Y)/t
  
  reg.null <- lm(Y ~ W.null-1)
  
  snd <- expand.grid(c(1:t),c(1:t))
  indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))
  
  snd.boot.est <- apply(snd, MARGIN = 1, function(x) { snd.boot.ind(reg.null$residuals,t,x[1],x[2])})
  frth.boot.est <- apply(indices, MARGIN = 1, function(x) { frth.boot.ind(reg.null$residuals,t,x[1],x[2],x[3],x[4])})
  
  C <- diag(n) %x% chol(solve(matrix(snd.boot.est,nrow = t, ncol = t)))
  
  var <- t(W.alt)%*%solve(diag(n) %x% matrix(snd.boot.est,nrow=t,ncol=t))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  
  return(sqrt(2*n)^{-1}*(W-n))
}
wald.fgls.robust <- function(Y,t,a,nrst,W.alt,W.null){
  n <- length(Y)/t
  
  # construct OLS estimator for $\alpha$
  ar <- a.est(Y,t,W.alt,W.null)
  omega <- OmegaCalcSymmetric(n,t,ar,P(W.alt))
  
  err.ols <- Y-crossprod(P(W.alt),Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  
  C <- diag(n) %x% chol(solve(Snd*VarCov(t,ar)))
  
  P.alt <- P(C%*%W.alt)
  
  var <- t(W.alt)%*%solve(diag(n) %x% (Snd*VarCov(t,ar)))%*%W.alt
  coef <- lm(C%*%Y ~ C%*%W.alt-1)$coef
  W <- t(coef)%*%var%*%coef
  stat.var <- StatVarW(n,t,a,nrst,C,W.alt,P.alt, Snd, Frth)
  return(sqrt(n/stat.var)^{-1}*(W/n-1))
}

F.gls <- function(Y,t,W.null,W.alt,P.alt,P.null,C,a,glsVar){
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  return(sqrt(nrst/glsVar)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
F.gls.nomom <- function(Y,w.null,W.alt,P.alt,P.null,C,a){
  nobs <- length(Y)
  n <- nobs/t
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  ar <- a
  
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  err.ols <- Y-crossprod(P.alt,Y)
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  P.alt <- P(C%*%W.alt)
  P.null <- P(C%*%W.null)
  stat.var <- StatVar(n,t,a,nrst,d,C,W.alt,P.alt,P.null,Snd,Frth)
  
  return(sqrt(nrst/stat.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
F.fgls <- function(Y,err.ols,t,ar,W.null,W.alt,P.alt){
  
  nobs <- length(err.ols)
  n <- nobs/t
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  d <- nrst/(nobs-nreg)
  
  # construct OLS estimator for $\alpha$
  
  omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
  
  arP <- err.ols[-seq(1,(n*t-t+1),by = t)] - ar*err.ols[-seq(t,(n*t),by = t)]
  
  Snd <- SecondErrEstimation(arP,omega[1])
  Frth <- FourthErrEstimation(arP,Snd,omega[1],omega[2],omega[3])
  C <- diag(n) %x% chol(solve(Snd*VarCov(t,ar)))
  
  P.null <- P(C%*%W.null)
  P.alt <- P(C%*%W.alt)
  Y.star <- C%*%Y
  X.star.null <- crossprod(P.null, C%*%Y)
  X.star.alt <- crossprod(P.alt,  C%*%Y)
  e.null <- (Y.star - X.star.null)
  e.alt  <- (Y.star - X.star.alt)
  
  fgls.var <- StatVar(n,t,ar,nrst,d,C,W.alt,P.alt,P.null,Snd, Frth)
  
  return(sqrt(nrst/fgls.var)*drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg))-1))
}
