setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


n <- 1000
t <- 5
a <- 0.5
re <- rnorm
W.alt <- diag(n) %x% rep.int(1,t)
W.null <- matrix(1,nrow = n*t, ncol = 1)
R <- diag(n)
dat <- dataGen(n,t,a,re)

nsim <- 100
dist <- c(1:nsim)
distGLS <- c(1:nsim)
var <- c(1:nsim)
for(i in 1:nsim){
  dat <- dataGen(n,t,a,re)
  dist[i] <- fGLS(dat,n,t,a,W.alt,W.null)
  #distGLS[i] <- GLS(dat,n,t,a,W.alt,W.null)
}

d <- density(distGLS)
#jpeg("glsARfiveKnown.jpg")
#plot(d, main = "ar = 0.0, nsim = 500, n = 500, t = 5\n GLS known AR Innovation Structure")
#curve(dnorm(x, mean=0, sd=1), col="darkblue", lwd=2, add=TRUE, yaxt="n")
#dev.off()
