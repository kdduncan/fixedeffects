setwd("C:/Users/kdduncan/OneDrive/Documents/papers/fixedeffects_reset")

# Canned Functions
##################

sapply(list.files(pattern="[.]R$", path="C:/Users/kdduncan/OneDrive/Documents/papers/fixedeffects_reset/mc", full.names=TRUE), source)

re2 <- function(n) rexp(n) - 1


##### 
# Functions



frth.true.est <- function(a,t,re){
  frth <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort))) 
  
  if(a == 0){
    AR <- re(500000)
  } else{
    AR <- arima.sim(model = list(ar = a),n = 500000, rand.gen = re)
  }
  frth.true.mom <- c(1:dim(frth)[1])
  for(j in 1:length(frth.true.mom)){
    seq1 <- frth[j,1]-1
    seq2 <- frth[j,2]-1
    seq3 <- frth[j,3]-1
    seq4 <- frth[j,4]-1
    
    maxs <- max(seq1,seq2,seq3,seq4)
    
    frth.true.mom[j] <- mean(AR[seq(1+seq1,500000-(maxs-seq1),4)]*AR[seq(1+seq2,500000-(maxs-seq2),4)]*AR[seq(1+seq3,500000-(maxs-seq3),4)]*AR[seq(1+seq4,500000-(maxs-seq4),4)])
  }
  
  return(frth.true.mom)
}

test <- replicate(1000,frth.true.est(.5,2,rnorm))
test2 <- replicate(1000,frth.true.est(.5,3,rnorm))

rowMeans(test)
rowMeans(test2)


frth.call <- function(n,t,a,re){
  frth.i <- unique(t(apply(expand.grid(c(1:t),c(1:t),c(1:t),c(1:t)),1,sort)))  
  
  frth.true <- rowMeans(replicate(100,frth.true.est(a,t,re))) 
  frth.est <- c(1:dim(frth.i)[1])
  
  
  x <- dataGen(n,t,a,re)
  
  for(j in 1:dim(frth.i)[1]){
    s <- frth.i[j,1]
    u <- frth.i[j,2]
    v <- frth.i[j,3]
    w <- frth.i[j,4]
    
    ids <- matrix(sample(c(1:(dim(x)[1]/t)),dim(x)[1]/t, replace = FALSE),ncol =2)
    
    #(x.u - y.u)(x.s-y.s) = (x.u*x.s - x.u*y.s - y.u*x.s + y.u*y.s)
    pair.fst <- x[t*(ids[,1]-1)+u]*x[t*(ids[,1]-1)+s]
    pair.snd <- -x[t*(ids[,1]-1)+u]*x[t*(ids[,2]-1)+s]
    pair.thrd <- -x[t*(ids[,2]-1)+u]*x[t*(ids[,1]-1)+s]
    pair.frth <- x[t*(ids[,2]-1)+u]*x[t*(ids[,2]-1)+s]
    
    
    frth.est[j] <- 1/2*mean((x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])*(x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])*(x[t*(ids[,1]-1)+v]-x[t*(ids[,2]-1)+v])*(x[t*(ids[,1]-1)+w]-x[t*(ids[,2]-1)+w]))
  }
  
  frth.est-frth.true
}


frthpairmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      frth.call(n,t,a,re)
    })))
    data.frame(mcdesign[i,], error = simavg, row.names = seq_along(simavg))
  }))
}

mcdesign <- expand.grid(n = c(1000,5000,10000),
                        t = 2,
                        e = c("rt","re2","rnorm"),
                        edf = c(8),
                        a = c(.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

nsim <- 100
mcrslts <- frthpairmc(mcdesign,nsim)
