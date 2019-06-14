
setwd("~/papers/fixedeffects")
sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


n <- 500
t <- 3
a <- 0
re2 <- function(n){rexp(n)-1}

snd.indices <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))
frth.indices <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))

MA <- c(1,ARMAtoMA(ar = a, lag.max = 3000))

a.fast.single <- function(sigmasq,t,s,u,MA){
  diff <- abs(s-u)
  
  return(sigmasq*sum(MA[1:(length(MA)-diff)]*MA[(1+diff):length(MA)]))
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


## Fourth.2 is objectively closer, but still off

Fourth.2 <- function(t,s,u,v,Snd,Frth,ar){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  
  difftv <- abs(order[1]-order[4])
  diffsv <- abs(order[2]-order[4])
  diffuv <- abs(order[3]-order[4])
  
  diffts <- abs(order[1]-order[2])
  difftu <- abs(order[1]-order[3])
  diffuv <- abs(order[3]-order[4])
  diffsv <- abs(order[2]-order[4])
  diffsu <- abs(order[2]-order[3])
  
  return((Frth-3*Snd^2)*sum(MA[(1+difftv):length(MA)]
                            *MA[(1+diffsv):(length(MA)-abs(order[2]-order[1]))]
                            *MA[(1+diffuv):(length(MA)-abs(order[3]-order[1]))]
                            *MA[1:(length(MA)-difftv)])
         +Snd^2*(sum(MA[(1+difftv):length(MA)]*MA[1:(length(MA)-difftv)])
                 *sum(MA[(1+diffsu):length(MA)]*MA[1:(length(MA)-diffsu)])
                 +sum(MA[(1+diffts):length(MA)]*MA[1:(length(MA)-diffts)])
                 *sum(MA[(1+diffuv):length(MA)]*MA[1:(length(MA)-diffuv)])
                 +sum(MA[(1+difftu):length(MA)]*MA[1:(length(MA)-difftu)])
                 *sum(MA[(1+diffsv):length(MA)]*MA[1:(length(MA)-diffsv)])))
}

ARsndmom <- function(t,s,ARsim){
  order <- sort(c(t,s))
  
  seq1 <- ARsim[1:(length(ARsim)-4)]
  seq2 <- ARsim[(1+abs(order[1]-order[2])):(length(ARsim)+abs(order[1]-order[2])-4)]
  
  return(mean(seq1*seq2))
}

ARsnddatmom <- function(n,p,t,s,ARdatsim){
  order <- sort(c(t,s))
  
  seq1 <- seq(1,n*p,by=p)
  seq2 <- seq(1+abs(order[1]-order[2]),n*p,by=p)
  
  ar1 <- ARdatsim[seq1]
  ar2 <- ARdatsim[seq2]
  
  mean(ar1*ar2)
}

ARmom <- function(t,s,u,v,ARsim){
  order <- sort(c(t,s,u,v))
  
  seq1 <- ARsim[1:(length(ARsim)-4)]
  seq2 <- ARsim[(1+abs(order[1]-order[2])):(length(ARsim)+abs(order[1]-order[2])-4)]
  seq3 <- ARsim[(1+abs(order[1]-order[3])):(length(ARsim)+abs(order[1]-order[3])-4)]
  seq4 <- ARsim[(1+abs(order[1]-order[4])):(length(ARsim)+abs(order[1]-order[4])-4)]
  
  return(mean(seq1*seq2*seq3*seq4))
}

ARdatmom <- function(n,p,t,s,u,v,ARdatsim){
  order <- sort(c(t,s,u,v))
  
  seq1 <- seq(1,n*p,by=p)
  seq2 <- seq(1+abs(order[1]-order[2]),n*p,by=p)
  seq3 <- seq(1+abs(order[1]-order[3]),n*p,by=p)
  seq4 <- seq(1+abs(order[1]-order[4]),n*p,by=p)
  
  ar1 <- ARdatsim[seq1]
  ar2 <- ARdatsim[seq2]
  ar3 <- ARdatsim[seq3]
  ar4 <- ARdatsim[seq4]
  
  mean(ar1*ar2*ar3*ar4)
}



mcdesign <- expand.grid(n = c(250,500),
                        t = 3,
                        e = c("rt","re2"),
                        edf = c(8),
                        a = c(0,.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)




domc <- function(mcdesign, nsim, snd.indices,frth.indices) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      errormom(n,t,a,re,snd.indices,frth.indices)
    })))
    data.frame(mcdesign[i,],data.frame(t(simavg)))
  }))}

errormom <- function(n,t,a,re,snd.indices,frth.indices){
  innovt <- re(1000)
  innovrslt <- re(10000)
  
  sigma.innov <- mean(c(innovrslt,innovt)^2)
  mu.innov <- mean(c(innovrslt,innovt)^4)
  
  ARsim <- if (a == 0) {
    innovrslt
  } else{
    arima.sim(n = 10000, list(ar = a), innov = re(10000), n.start = 1000, start.innov = re(1000))
  }
  
  Y <- dataGen(n,t,a,re)[,1]
  
  snd.rslt.mat.indv <- apply(snd.indices,1,function(x){ARsnddatmom(n,t,x[1],x[2],Y)})
  snd.rslt.mat.ar<- apply(snd.indices,1,function(x){ARsndmom(x[1],x[2],ARsim)})
  snd.rslt.mat.gr <-apply(snd.indices,1,function(x){snd.boot.ind(Y,t,x[1],x[2])})
    
  frth.rslt.mat.indv <- apply(frth.indices,1,function(x){ARdatmom(n,t,x[1],x[2],x[3],x[4],Y)})
  frth.rslt.mat.ar <- apply(frth.indices,1,function(x){ARmom(x[1],x[2],x[3],x[4],ARsim)})
  frth.rslt.mat.gr <- apply(frth.indices,1,function(x){frth.boot.ind(Y,t,x[1],x[2],x[3],x[4])})
  
  return(c("sigma.innov" = sigma.innov, "mu.innov" = mu.innov,
           "snd.rslt.mat.ar"=as.matrix(snd.rslt.mat.ar-snd.rslt.mat.indv), "frth.rslt.mat.ar"= as.matrix(frth.rslt.mat.ar-frth.rslt.mat.indv),
           "snd.gr" = as.matrix(snd.rslt.mat.gr-snd.rslt.mat.indv), "frth.gr" = as.matrix(frth.rslt.mat.gr-frth.rslt.mat.indv)))
}



nsim <- 1000
mcrslt <- domc(mcdesign, nsim, snd.indices, frth.indices)
####

mcdesign.target <- expand.grid(n = c(250,500),
                               t = 3,
                               e = c("rt","re2"),
                               edf = c(8),
                               a = c(0,.5),
                               stringsAsFactors = FALSE)
mcdesign.target$edf <- ifelse(mcdesign.target$e != "rt", NA, mcdesign.target$edf)
mcdesign.target <- unique(mcdesign.target)
row.names(mcdesign.target) <- seq_along(mcdesign.target$n)

mcdesign.target$snd.true <- c(8/6,8/6,1,1,8/6,8/6,1,1)
mcdesign.target$mu.true <- c(8,8,9,9,8,8,9,9)

target <- matrix(0,ncol = 2*(dim(snd.indices)[1]+dim(frth.indices)[1]),nrow = dim(mcdesign)[1])
for(i in 1:dim(mcdesign.target)[1]){
  target[i,] <- c(apply(snd.indices,1,function(x){a.fast.single(mcdesign.target[i,6],mcdesign.target[i,2],x[1],x[2],MA = c(1,ARMAtoMA(ar = mcdesign.target[i,5], lag.max = 3000)))}),
                  apply(snd.indices,1,function(x){a.fast.single(mcdesign.target[i,6],mcdesign.target[i,2],x[1],x[2],MA = c(1,ARMAtoMA(ar = mcdesign.target[i,5], lag.max = 3000)))}),
  apply(frth.indices,1,function(x){(Fourth.2(x[1],x[2],x[3],x[4],mcdesign.target[i,6],mcdesign.target[i,7],mcdesign.target[i,5]))}),
  apply(frth.indices,1,function(x){(Fourth.2(x[1],x[2],x[3],x[4],mcdesign.target[i,6],mcdesign.target[i,7],mcdesign.target[i,5]))}))
  
}
target <- data.frame(target)

mcdesign.target <- cbind(mcdesign.target,target)


mcdesign.final <- mcrslt
mcdesign.final[6:49] <- mcdesign.final[6:49]-mcdesign.target[6:49]

mcdesign.final$snd.ar.sum <- rowSums(mcdesign.final[c(match("snd.rslt.mat.ar1",colnames(mcdesign.final)):match("snd.rslt.mat.ar6",colnames(mcdesign.final)))])
mcdesign.final$snd.indv.sum <- rowSums(mcdesign.final[c(match("snd.rslt.mat.indv1",colnames(mcdesign.final)):match("snd.rslt.mat.indv6",colnames(mcdesign.final)))])

mcdesign.final$frth.ar.sum   <- rowSums(mcdesign.final[c(match("frth.rslt.mat.ar1",colnames(mcdesign.final)):match("frth.rslt.mat.ar15",colnames(mcdesign.final)))])
mcdesign.final$frth.indv.sum <- rowSums(mcdesign.final[c(match("frth.rslt.mat.indv1",colnames(mcdesign.final)):match("frth.rslt.mat.indv15",colnames(mcdesign.final)))])


report.3 <- mcdesign.final[names(mcdesign.final) %in% c("n","t","a","re","edf","sigma.innov","mu.innov","snd.ar.sum","snd.indv.sum","frth.ar.sum","frth.indv.sum")]

save.image("ARMomentsCorrect2.Rdata")
