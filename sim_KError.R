# This program follows the results of Lemma 2.1 to estimate the second moments of a variety of
# AR(1) processes and judge the efficiency of the proof.  

setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


# number simulations for each proposed AR(1) process
nsim <- 1000

n = 1000 # number of individualst = 3 # number of time periods we observe each individual
a <- c(.5) # proposed set of AR(1) coefficients to do the bias correction on
re <- rnorm # innovations 

W.alt <- diag(n) %x% rep(1,t)
P.alt <- P(W.alt) # projection matrix for the design matrix


indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))

diff.total <- matrix(0, nrow = nsim, ncol = dim(indices)[1])


for(k in 1:nsim){
    dat <- dataGen(n,t,a[j],re)
    
    sq.1 <- seq(t-1,n*t-1,t)
    sq.2 <- seq(t,n*t,t)
    act <- dat[sq.2,2]
    
    CrossProd <- crossprod(P.alt,dat[,1])[sq.2]
    
    
    K <- c(1:dim(indices)[1])
    
    K.true <- c(1:dim(indices)[1])
    
    for(i in 1:dim(indices)[1]){
      sq.1 <- seq(indices[i,1],(n-1)*t+indices[i,1], by = t)
      sq.2 <- seq(indices[i,2],(n-1)*t+indices[i,2], by = t)
      sq.3 <- seq(indices[i,3],(n-1)*t+indices[i,3], by = t)
      sq.4 <- seq(indices[i,4],(n-1)*t+indices[i,4], by = t)
      
      A.ts <- A.s[c(sq.1,sq.2)]
      A.uv <- A.s[c(sq.3,sq.4)]
      K.true[i] <- mean(dat[sq.1,1]*dat[sq.2,1]*dat[sq.3,1]*dat[sq.4,1])
      K[i] <- Fourth(indices[i,1],indices[i,2],indices[i,3],indices[i,4],1,3,a)
    }
    diff.total[k,] <- K.true-K
}

colMeans(diff.total)

# FORGETTING TO ADD IN THE IMPACTS OF C ON THE TERMS!!! Not calculating them AT ALL!!

#jpeg('a5sndCorrect.jpg')
#hist(as.vector(1-2*(1-a[j])*P.alt[1,1]+(1-a[j])^{2}*P.alt[1,1:t]%*%VarCov(t,a[j])%*%as.vector(P.alt[1:t,1]))-(first.term+second.term+third.term), xlab = "diff", main = "AR = 0.5, nsim = 500, n = 1000;\n Differences between finite sample and asymptotic theory")
#dev.off()
