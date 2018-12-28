setwd("C:/Users/kdduncan/OneDrive/Documents/papers/fixedeffects_reset")

# Canned Functions
##################

sapply(list.files(pattern="[.]R$", path="C:/Users/kdduncan/OneDrive/Documents/papers/fixedeffects_reset/mc", full.names=TRUE), source)

re2 <- function(n) rexp(n) - 1


##### 
# Functions

snd.true.est <- function(a,t,re){
  
  snd <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))  
  
  if(a == 0){
    AR <- re(10000)
  } else{
    AR <- arima.sim(model = list(ar = a),n = 10000, rand.gen = re,n.start = 5000)
  }
  snd.true.mom <- c(1:dim(snd)[1])
  for(j in 1:length(snd.true.mom)){
    seq1 <- snd[j,1]-1
    seq2 <- snd[j,2]-1
    
    snd.true.mom[j] <- mean(AR[seq(1+seq1,9996-seq1,4)]*AR[seq(1+seq2,9996-seq2,4)])
  }
  return(snd.true.mom)
}


#####
#Design

mcdesign <- expand.grid(n = c(1000,5000,10000),
                        t = 2,
                        e = c("rt","re2","rnorm"),
                        edf = c(8),
                        a = c(.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)


#####
# MC

snd.call <- function(n,t,a,re){
  snd.i <- unique(t(apply(expand.grid(c(1:t),c(1:t)),1,sort)))  
  
  snd.true <- rowMeans(replicate(1000,snd.true.est(a,t,re))) 
  snd.est <- c(1:dim(snd.i)[1])
  
  
  x <- dataGen(n,t,a,re)
  
  for(j in 1:dim(snd.i)[1]){
    s <- snd.i[j,1]
    u <- snd.i[j,2]
    
    ids <- matrix(sample(c(1:(dim(x)[1]/t)),dim(x)[1]/t, replace = FALSE),ncol =2)
    
    #(x.u - y.u)(x.s-y.s) = (x.u*x.s - x.u*y.s - y.u*x.s + y.u*y.s)
    pair.fst <- x[t*(ids[,1]-1)+u]*x[t*(ids[,1]-1)+s]
    pair.snd <- -x[t*(ids[,1]-1)+u]*x[t*(ids[,2]-1)+s]
    pair.thrd <- -x[t*(ids[,2]-1)+u]*x[t*(ids[,1]-1)+s]
    pair.frth <- x[t*(ids[,2]-1)+u]*x[t*(ids[,2]-1)+s]
    
    
    snd.est[j] <- 1/2*mean(pair.fst+pair.snd+pair.thrd+pair.frth)
  }
  
  snd.est-snd.true
}


sndpairmc <- function(mcdesign,nsim){
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      
      snd.call(n,t,a,re)
    })))
    data.frame(mcdesign[i,], error = simavg, row.names = seq_along(simavg))
  }))
}

nsim <- 1000
mcrslts <- sndpairmc(mcdesign,nsim)
