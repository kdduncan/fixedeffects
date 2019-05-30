set.seed(50014)
setwd("~/papers/fixedeffects_reset")

#detach("package:ggmap",unload = TRUE)

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)

a.fast.single <- function(sigmasq,t,s,u,MA){
  diff <- abs(s-u)
  
  return(sigmasq*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)]))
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


nsim <- 5000
test.diff <- c(1:nsim)
mean.diff <- c(1:nsim)

n <- 500
t <- 3
a <- 0.5
#re <- rnorm
re <- function(n){rt(n,8)}

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt - P.null

nobs <- n*t
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

snd.index <- expand.grid(c(1:t),c(1:t))
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))

MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
sigma.true <- mean(re(1000000)^2)
mu.true <- mean(re(1000000)^4)
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA)})
Omega.mat <- matrix(Omega.true,nrow=t,ncol=t)
Sigma <-  diag(n)%x% Omega.mat

mean.target <- sum(diag(Sigma%*%(P.alt-P.null)/nrst))

frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})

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
  
  mu.lead <- frth.true[i]*sum(P.star[seq1,seq2]*P.star[seq3,seq4])
  sigma.suvw.lead <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[seq1,seq2]*P.star[seq3,seq4])
  sigma.svwu.lead <- Omega.mat[s,v]*Omega.mat[w,u]*sum(P.star[seq1,seq3]*P.star[seq2,seq4])
  sigma.swuv.lead <- Omega.mat[s,w]*Omega.mat[u,v]*sum(P.star[seq1,seq4]*P.star[seq2,seq3])
  
  sigma.suvw <- Omega.mat[s,u]*Omega.mat[v,w]*sum(P.star[seq1,seq2])*sum(P.star[seq3,seq4])
  sigma.svwu <- Omega.mat[s,v]*Omega.mat[u,w]*DubSum(n,t,s,v,u,w,P.star)
  sigma.swuv <- Omega.mat[s,w]*Omega.mat[u,v]*DubSum(n,t,s,w,u,v,P.star)
  
  sum <- sum + mu.lead-sigma.suvw.lead-sigma.svwu.lead-sigma.swuv.lead+sigma.suvw+sigma.svwu+sigma.swuv
}



for(i in 1:nsim){
  

  
  all.dat <- dataGen(n,t,a,re)
  Y <- all.dat[,1]
  innov <- all.dat[,2]
  
  ols.alt <- Y - crossprod(P.alt,Y)
  ols.null <- Y - crossprod(P.null, Y)
  
  nobs <- length(Y)
  nreg <- ncol(W.alt)
  nrst <- nreg - ncol(W.null)
  
  # compute final test statistics
  Wald.ols.raw <-nrst^(1/2)*drop(((crossprod(ols.null) - crossprod(ols.alt))/nrst))
  emp.wald <- nrst^(1/2)*(t(Y)%*%(P.alt-P.null)%*%Y)/nrst
  
  
  
    
  test.diff[i] <- ifelse(abs(Wald.ols.raw-emp.wald)<.0000000005,1,0)
  mean.diff[i] <- Wald.ols.raw
}

sum(test.diff)
hist(mean.diff-nrst^(1/2)*mean.target)
var(mean.diff-nrst^(1/2)*mean.target)
(1/n)*sum
