
# Unused Code that Graphs Distribution of Alpha Monte Carlo Draws
#####

nsim <- 100
n <- 500
t <- 3
a <- .9
re <- function(x){rt(x,12)}
W.null <- matrix(1,nrow = n*t, ncol = 1)
W.alt <- diag(n) %x% rep.int(1,t)
P.null <- P(W.null)
P.alt <- P(W.alt)
rslts <- matrix(0,nrow = nsim,ncol=1)
for(i in 1:nsim){
#frth.true <-  rowMeans(replicate(100,frth.true.est(a,t,re)))



ar <- NA

while(is.na(ar)){
  Y <- dataGen(n,t,a,re)[,1]
  ar <- a.est(Y,t,W.null,W.alt)
}
rslts[i] <- ar
#omega <- OmegaCalcSymmetric(n,t,ar,P.alt)
}
err.null <- Y
err.ols <- Y-crossprod(P.alt,Y)

arP <- err.ols[seq(t,n*t,by = t)] - ar*err.ols[seq(1,(n*t-t+1),by = t)]


frth.indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))

frth.subsample <- apply(frth.indices,1,function(x){mean(replicate(1,frth.boot.ind(err.null,t,x[1],x[2],x[3],x[4])))})

sigma.est <- mean(arP^2)/omega[1] 

snd.analytic <- Second(sigma.est,t,a)
# fourth moments subsample

frth.indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))

frth.subsample <- apply(frth.indices,1,function(x){mean(replicate(1,frth.boot.ind(err.null,t,x[1],x[2],x[3],x[4])))})

# fourth moments analytic

mu.est <- FourthErrEstimation(arP,sigma.est,omega[1],omega[2],omega[3])
#mu <- mean(re(1000000)^4)
#sigma <- mean(re(1000000)^2)
frth.analytic <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.est,mu.est,a)))})


rslts[i,1] <- mean(frth.subsample-frth.true)
#rslts[i,2] <- (mu.est - mu)
rslts[i,2] <- mean(frth.analytic-frth.true)
}

#rslts.frame <- matrix(0,nrow = dim(mcdesign)[1],ncol = dim(mcdesign)[2]+2)
#jpeg("MCDesignAlpha.jpeg")
#for(i in seq_along(mcdesign$n)){
#  tmp.dat <- unlist(with(mcdesign[i,], replicate(nsim, {
#   W.alt <- diag(n) %x% rep(1,t)
#    W.null <- matrix(1,nrow = n*t, ncol = 1)
#    re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
#    Y <- dataGen(n,t,a,re)[,1]
#    return(as.numeric(a.est(Y,t,W.null,W.alt))-a)
#  })))
#  
#  if(i == 1){
#    plot(density(tmp.dat), xlim = c(-.4 , .4),ylim = c(0,7),  main = paste("Distribution of MC Design Row ",i,sep = ""), xlab = "hat alpha")
#  
# }
#  else{
#    lines(density(tmp.dat),col = i)
#  }
#
#}
#dev.off()
#####





# Monte Carlo Functions
#####


frth.subsample <- rowMeans(replicate(nsim, frth.subsample.accuracy(n,t,a,re,P.null)))
frth.true <- rowMeans(replicate(nsim,frth.true.est(a,t,re))) 

rslts <- matrix(0,nrow = 5*dim(mcdesign)[1],ncol = nsim)
for(i in 1:dim(mcdesign)[1]){
  rslts[(5*(i-1)+1):5*i,] <- as.matrix(with(mcdesign[i,], replicate(nsim, {
    P.null <- P(matrix(1,nrow = n*t, ncol = 1))
    re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
    tmp <- arima.sim(n = 10000,list(ar = a),rand.gen=re)
    
    Y <- dataGen(n,t,a,re)[,1]
    
    #  snd.true <- rowMeans(replicate(10000,snd.true.est(a,t,re)))
    
    
    # snd <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
    
    indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))
    
    frth.subsample.accuracy(n,t,a,re,P.null)-frth.true
  })))
}
