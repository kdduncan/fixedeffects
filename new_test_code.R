rm(list = ls())
set.seed(3000)
#setwd("~/papers/fixedeffects_reset")
setwd("~/Documents/papers/fixedeffects")
load("testCode.Rdata")
library(parallel)
library(matrixcalc)
library(tidyr)
library(prodlim)
#detach("package:ggmap",unload = TRUE)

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

mcdesign <- expand.grid(n = c(250,500),
                        t = 3,
                        e = c("rt","re2"),
                        edf = c(8),
                        a = c(0,.5),
                        stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)
## General Test Case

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
numCores <- detectCores()-1



temp.pal.var <- RepParallel(1000,{
  
  
  sigma.true <- mean(re(1000000)^2)
  mu.true <- mean(re(1000000)^4)
  MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
  
  Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})
  frth.true <- apply(frth.indices,1,function(x){mean(replicate(1,Fourth.2(x[1],x[2],x[3],x[4],sigma.true,mu.true,a)))})
  
  nrst*(varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-1)
}, mc.cores = numCores)

Var.tr <- mean(temp.pal.var)

start_time <- Sys.time()

ols.norm.mc <- as.data.frame(t(RepParallel(500,ols.stats(n,t,a,Var.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores)))

end_time <- Sys.time()

end_time - start_time


mean(ols.norm.mc$Wald.ols.tr)
var(ols.norm.mc$Wald.ols.tr)
var(ols.norm.mc$Wald.tr.norm)

mean(ols.norm.mc$Wald.ols.ar)
var(ol.norms.mc$Wald.ols.ar)
var(ols.norm.mc$Wald.ar.norm,na.rm=T)

mean(ols.norm.mc$Wald.ols.gr)
var(ols.norm.mc$Wald.ols.gr)
var(ols.norm.mc$Wald.gr.norm)

plot(density(rnorm(1000000)),ylim = range(0,.425))
lines(density(ols.norm.mc$Wald.tr.norm),col=2)
lines(density(ols.norm.mc$Wald.ar.norm),col=3)
lines(density(ols.norm.mc$Wald.gr.norm),col=4)

  save.image("testCode.Rdata")

start_time.2 <- Sys.time()

a <- 0.5

sigma.true <- mean(re(1000000)^2)
MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,t,x[1],x[2],MA.true)})


# this is terribly off for a != 0
temp.pal.var <- RepParallel(5000,{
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

Var.tr <- mean(temp.pal.var)

#varest.sym(n,t,frth.indices,frth.true,Omega.true,P.star/nrst)-var(ols.norm.mc.2$Wald.ols.tr)/nrst

ols.norm.mc.2 <- as.data.frame(t(RepParallel(5000,ols.stats(n,t,a,Var.tr,W.alt,P.alt,P.null,P.star,W.null,re,W.alt.tmp,W.null.tmp,P.alt.tmp,P.null.tmp,P.star.tmp), mc.cores = numCores)))

end_time.2 <- Sys.time()

end_time.2 - start_time.2

mean(ols.norm.mc.2$Wald.ols.tr)
var(ols.norm.mc.2$Wald.ols.tr)
var(ols.norm.mc.2$Wald.tr.norm)

mean(ols.norm.mc.2$Wald.ols.ar)
var(ols.norm.mc.2$Wald.ols.ar)
var(ols.norm.mc.2$Wald.ar.norm,na.rm=T)

mean(ols.norm.mc.2$Wald.ols.gr) 
var(ols.norm.mc.2$Wald.ols.gr)
var(ols.norm.mc.2$Wald.gr.norm)


plot(density(rnorm(1000000)),ylim = range(0,.425))
lines(density(ols.norm.mc.2$Wald.tr.norm),col=2)
lines(density(ols.norm.mc.2$Wald.ar.norm),col=3)
lines(density(ols.norm.mc.2$Wald.gr.norm),col=4)


