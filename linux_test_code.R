      
  setwd("~/Documents/papers/fixedeffects")
  #load("testCode.Rdata")
  library(parallel)
  library(matrixcalc)
  library(prodlim)
  
  sapply(list.files(pattern="[.]R$", path="./mc", full.names=TRUE), source)
        
  RepParallel <- function(n, expr, simplify = "array",...) {
          answer <-
            mclapply(integer(n), eval.parent(substitute(function(...) expr)),...)
          if (!identical(simplify, FALSE) && length(answer)) 
            return(simplify2array(answer, higher = (simplify == "array")))
          else return(answer)
        }
        
         #no_cores <- detectCores()-1
        
        ## MC Design
        
  mcdesign <- expand.grid(n = c(500),
                          s = 3,
                          e = c("rnorm","rt"),
                          edf = c(8),
                          a = c(0,.5),
                          stringsAsFactors = FALSE)
  mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
  mcdesign <- unique(mcdesign)
  row.names(mcdesign) <- seq_along(mcdesign$n)
        
        
  ParallelMethod <- function(n,s,a,re,nsim,numCores){
          
          W.alt <- diag(n) %x% rep.int(1,s)
          W.null <- matrix(1,nrow = n*s, ncol = 1)
          P.alt <- P(W.alt)
          P.null <- P(W.null)
          P.star <- P.alt-P.null
          
          W.alt.tmp <- diag(n/2) %x% rep.int(1,s)
          W.null.tmp <- matrix(1,nrow = n/2*s, ncol = 1)
          P.alt.tmp <- P(W.alt.tmp)
          P.null.tmp <- P(W.null.tmp)
          P.star.tmp <- P.alt.tmp-P.null.tmp
          
          
          nobs <- length(n*s)
          nreg <- ncol(W.alt)
          nrst <- nreg - ncol(W.null)
          
          snd.index <- expand.grid(c(1:s),c(1:s))
          frth.indices <- expand.grid(c(1:s),c(1:s),c(1:s),c(1:s))
          
          temp.pal.var <- mean(unlist(RepParallel(50,{
            
            sigma.true <- mean(re(1000000)^2)
            mu.true <- mean(re(1000000)^4)
            MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
            
            Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,s,x[1],x[2],MA.true)})
            Omega.tr.mat <- matrix(Omega.true,nrow=s,ncol=s)
            Sigma.tr <-  diag(n)%x% Omega.tr.mat
            mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
            
            frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
            
            nrst*(varest.sym(n,s,frth.indices,frth.true,Omega.true,P.star/nrst)-mean.tr.target^2)
          }, mc.cores = numCores)))
          
          
          #dnorm(RepParallel(nsim,ols.Norm(n,t,a,temp.pal.var,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores))
          
          pnorm(RepParallel(nsim,ols.stats(n,s,a,temp.pal.var,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores))
        }
     
  ParallelMethod2 <- function(n,s,a,re,nsim,numCores){
    
    W.alt <- diag(n) %x% rep.int(1,s)
    W.null <- matrix(1,nrow = n*s, ncol = 1)
    P.alt <- P(W.alt)
    P.null <- P(W.null)
    P.star <- P.alt-P.null
    
    W.alt.tmp <- diag(n/2) %x% rep.int(1,s)
    W.null.tmp <- matrix(1,nrow = n/2*s, ncol = 1)
    P.alt.tmp <- P(W.alt.tmp)
    P.null.tmp <- P(W.null.tmp)
    P.star.tmp <- P.alt.tmp-P.null.tmp
    
    
    nobs <- length(n*s)
    nreg <- ncol(W.alt)
    nrst <- nreg - ncol(W.null)
    
    snd.index <- expand.grid(c(1:s),c(1:s))
    frth.indices <- expand.grid(c(1:s),c(1:s),c(1:s),c(1:s))
    
    temp.pal.var <- mean(unlist(RepParallel(100,{
      
      sigma.true <- mean(re(1000000)^2)
      mu.true <- mean(re(1000000)^4)
      MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
      
      Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
      Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
      Sigma.tr <-  diag(n)%x% Omega.tr.mat
      mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
      
      frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
      
      nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-mean.tr.target^2)
    }, mc.cores = numCores)))
    
    
    #dnorm(RepParallel(nsim,ols.Norm(n,t,a,temp.pal.var,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores))
    
    pnorm(RepParallel(nsim,ols.tr(n,s,a,temp.pal.var,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores))
  }
  
  TRVar <- function(n,s,a,re,nsim,numCores){
    
    W.alt <- diag(n) %x% rep.int(1,s)
    W.null <- matrix(1,nrow = n*s, ncol = 1)
    P.alt <- P(W.alt)
    P.null <- P(W.null)
    P.star <- P.alt-P.null
    
    W.alt.tmp <- diag(n/2) %x% rep.int(1,s)
    W.null.tmp <- matrix(1,nrow = n/2*s, ncol = 1)
    P.alt.tmp <- P(W.alt.tmp)
    P.null.tmp <- P(W.null.tmp)
    P.star.tmp <- P.alt.tmp-P.null.tmp
    
    
    nobs <- length(n*s)
    nreg <- ncol(W.alt)
    nrst <- nreg - ncol(W.null)
    
    snd.index <- expand.grid(c(1:s),c(1:s))
    frth.indices <- expand.grid(c(1:s),c(1:s),c(1:s),c(1:s))
    
    temp.pal.var <- mean(unlist(RepParallel(nsim,{
      
      sigma.true <- mean(re(1000000)^2)
      mu.true <- mean(re(1000000)^4)
      MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
      
      Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
      Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
      Sigma.tr <-  diag(n)%x% Omega.tr.mat
      mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
      
      frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
      
      nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-mean.tr.target^2)
    }, mc.cores = numCores)))
    
    temp.pal.var
  } 
  
  domc <- function(mcdesign, nsim,numCores, size = 0.05) {
          do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
            simavg <- rowMeans(with(mcdesign[i,],{
              
              re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
              
              ParallelMethod(n,s,a,re,nsim,numCores)
              })<size,na.rm = T)
            data.frame(mcdesign[i,],colnames = names(simavg), r.prob = simavg, row.names = seq_along(simavg))
          }))}
  
  domc.tr <- function(mcdesign, nsim,numCores, size = 0.05) {
    do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
      simavg <- mean(with(mcdesign[i,],{
        
        re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
        
        TRVar(n,s,a,re,nsim,numCores)
      }),na.rm = T)
      data.frame(mcdesign[i,], V.tr = simavg, row.names = seq_along(simavg))
    }))}
        
        
        
  numCores <- detectCores()-1
        
  nsim <- 500
  mc.small <- domc(mcdesign,nsim,numCores)
      
  save.image("smallDesign2.Rdata")

  
## General Test Case

nsim <- 1000

n <- 500
t <- 3
a <- 0
re <- rnorm

W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt-P.null

W.alt.tmp <- diag(n/2) %x% rep.int(1,t)
W.null.tmp <- matrix(1,nrow = n/2*t, ncol = 1)
P.alt.tmp <- P(W.alt.tmp)
P.null.tmp <- P(W.null.tmp)
P.star.tmp <- P.alt.tmp-P.null.tmp


nobs <- length(n*t)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

snd.index <- expand.grid(c(1:t),c(1:t))
frth.indices <- expand.grid(c(1:t),c(1:t),c(1:t),c(1:t))

# temp.var <- replicate(100,{
#   
#   
#   sigma.true <- mean(re(1000000)^2)
#   mu.true <- mean(re(1000000)^4)
#   MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
#   
#   Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
#   frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
#  
#   nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-1)
# })

# on linux only
numCores <- detectCores()-2



start_time <- Sys.time()


temp.pal.var <- RepParallel(5000,{
  
  
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-1)
}, mc.cores = numCores)

Var.tr <- mean(unlist(temp.pal.var))

ols.norm.mc <- as.data.frame(t(RepParallel(5000,ols.stats(n,t,a,Var.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores)))


a <- 0.5

temp.a.var <- RepParallel(500,{
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-mean.tr.target^2)
}, mc.cores = numCores)

Var.a.tr <- mean(unlist(temp.a.var))


ols.norm.mc.2 <- as.data.frame(t(RepParallel(5000,ols.stats(n,t,a,Var.a.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores)))

re <- funnction(n){rt(n,8)}

temp.a.rt.var <- RepParallel(500,{
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  Omega.tr.mat <- matrix(Omega.true,nrow=t,ncol=t)
  Sigma.tr <-  diag(n)%x% Omega.tr.mat
  mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
  
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-mean.tr.target^2)
}, mc.cores = numCores)

Var.a.rt.tr <- mean(unlist(temp.a.var))

ols.rt.mc.2 <- as.data.frame(t(RepParallel(5000,ols.stats(n,t,a,Var.a.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores)))


end_time <- Sys.time()

end_time - start_time



save.image("threeOLSNormed.Rdata")


mean((pnorm(ols.norm.mc$Wald.tr.norm) < .05))
mean((pnorm(ols.norm.mc$Wald.ar.norm) < .05))
mean((pnorm(ols.norm.mc$Wald.gr.norm) < .05))

mean((pnorm(ols.norm.mc.2$Wald.tr.norm) < .05))
mean((pnorm(ols.norm.mc.2$Wald.ar.norm) < .05))
mean((pnorm(ols.norm.mc.2$Wald.gr.norm) < .05))


mean((pnorm(ols.rt.mc.2$Wald.tr.norm) < .05))
mean((pnorm(ols.rt.mc.2$Wald.ar.norm) < .05))
mean((pnorm(ols.rt.mc.2$Wald.gr.norm) < .05))


x <- seq(-4,4,length =1000)
hx <- dnorm(x)

png("ar0norm.png")
plot(x,hx,type="l",main = "Distribution of True, AR, and Test Variants \n with AR(1) =0, Normal Errors")

lines(density(ols.norm.mc$Wald.tr.norm),col=2)
lines(density(ols.norm.mc$Wald.ar.norm),col=3)
lines(density(ols.norm.mc$Wald.gr.norm),col=4)


labels <- c("Normal pdf","True","AR","GR")
colors <- c(1,2,3,4)
legend("topright",inset=.05,title="Tests", labels ,lwd=2,col = colors)
dev.off()

png("ar5norm.png")

plot(x,hx,type="l",main = "Distribution of True, AR, and Test Variants \n with AR(1) = .5 Normal Errors")

lines(density(ols.norm.mc.2$Wald.tr.norm),col=2)
lines(density(ols.norm.mc.2$Wald.ar.norm),col=3)
lines(density(ols.norm.mc.2$Wald.gr.norm),col=4)


labels <- c("Normal pdf","True","AR","GR")
colors <- c(1,2,3,4)
legend("topright",inset=.05,title="Tests", labels ,lwd=2,col = colors)
dev.off()

png("ar5st8.png")
plot(x,hx,type="l",main = "Distribution of True, AR, and Test Variants \n with AR(1) = .5 Student T(8) Errors")

lines(density(ols.rt.mc.2$Wald.tr.norm),col=2)
lines(density(ols.rt.mc.2$Wald.ar.norm),col=3)
lines(density(ols.rt.mc.2$Wald.gr.norm),col=4)

labels <- c("Normal pdf","True","AR","GR")
colors <- c(1,2,3,4)
legend("topright",inset=.05,title="Tests", labels ,lwd=2,col = colors)
dev.off()
  

