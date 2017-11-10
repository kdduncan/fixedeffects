setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


n <- 500
t <- 5
a <- 0.5
re <- rnorm
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
R <- diag(n)
dat <- dataGen(n,t,a,re)

nsim <- 100
dist <- c(1:nsim)
var <- c(1:nsim)
for(i in 1:nsim){
  dat <- dataGen(n,t,a,re)
  dist[i] <- fGLS(dat,n,t,a,W.alt,W.null)
  var[i] <- StatVar(dat,n,t,a,W.alt,W.null)
}
