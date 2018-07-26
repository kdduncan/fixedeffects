n <- 1000
t <- 3
a <- 0.5
L.max <- 1000

sumMA <- function(d,c,a,L.max){
  # l defined as j-i
  MA <- c(1,ARMAtoMA(a,lag.max=L.max))
  if(d >= c){
    sum(MA[1:(length(MA)-d)]*MA[(1+d):length(MA)])*(sum(MA[1:(length(MA)-c)]*MA[(1+c):length(MA)])-MA[(1+c)]*MA[1])
  }else{
    sum(MA[1:(length(MA)-d)]*MA[(1+d):length(MA)])*(sum(MA[1:(length(MA)-c)]*MA[(1+c):length(MA)]))
  }
    
}

notIn <- function(L.max){
  feed <- matrix(NA,ncol = L.max, nrow = L.max)
  feed[,1] <- c(1:L.max)
  for(i in 1:L.max){
    feed[i,2:L.max] <- feed[c(-i),1]  
  }
  return(feed)
}


## direct empirical
nsim <- 1000
cross1111 <- c(1:nsim)
frth.approx <- c(1:nsim)
first.term <- c(1:nsim)
second.term <- c(1:nsim)
thrd.term <- c(1:nsim)
frth.term <- c(1:nsim)
fifth.term <- c(1:nsim)

frth.mean <- c(1:nsim)
first.mean <- c(1:nsim)
second.mean <- c(1:nsim)
thrd.mean <- c(1:nsim)
frth.mean <- c(1:nsim)
fifth.mean <- c(1:nsim)
for(k in 1:nsim){
  MA <- c(1,ARMAtoMA(a,lag.max=100))
  innov.p <- rnorm(20000)
  Y <- arima.sim(model = list(ar = a), n = 10000,innov = innov.p[10001:20000],n.start = 10000,start.innov = innov.p[1:10000])
  Y.est <- c(1:(10000-100))
  for(i in 1:(10000-100)){
    Y.est[i] <- sum(MA*(rev(innov.p[(20001-i-100):(20001-i)])))
  }
    frth.approx <- ((a*Y.est[2:9900])^4+4*(a*Y.est[2:9900])^3*rev(innov.p[10102:20000])+6*rev(innov.p[10102:20000])^2*(a*Y.est[2:9900])^2+4*(a*Y.est[2:9900])*rev(innov.p[10102:20000])^3+rev(innov.p[10102:20000])^4)
    first.term <- (a*Y.est[2:9900])^4
    second.term <- 4*(a*Y.est[2:9900])^3*rev(innov.p[10102:20000])
    thrd.term <- 6*rev(innov.p[10102:20000])^2*(a*Y.est[2:9900])^2
    frth.term <- 4*(a*Y.est[2:9900])*rev(innov.p[10102:20000])^3
    fifth.term <- rev(innov.p[10102:20000])^4
  
    frth.mean[k] <- mean(frth.approx)
  first.mean[k] <- mean(first.term)
  second.mean[k] <- mean(second.term)
  thrd.mean[k] <- mean(thrd.term)
  frth.mean[k] <- mean(frth.term)
  fifth.mean[k] <- mean(fifth.term)
  
  cross1111[k] <- mean(Y.est^{4})
}

rev(Y[101:10000])-Y.est 
# basically zero, 
#implies y[10000]=Y.est[1]. 
#so y[10k] = a*y[9999]+innov.p[200000]
rev(Y[101:10000])-rev(a*Y[100:9999]+innov.p[10101:20000]) # actually zero
rev(Y[102:10000])-(a*Y.est[2:9900]+rev(innov.p[10102:20000])) # basically zero
hist(rev(Y[102:10000]^{4})-(a*Y.est[2:9900])^4-4*(a*Y.est[2:9900])^3*rev(innov.p[10102:20000])
-6*rev(innov.p[10102:20000])^2*(a*Y.est[2:9900])^2-4*(a*Y.est[2:9900])*rev(innov.p[10102:20000])^3-rev(innov.p[10102:20000])^4)

MA <- c(1,ARMAtoMA(a,lag.max=100))
innov.p <- rnorm(20000)
Y <- arima.sim(model = list(ar = a), n = 10000,innov = innov.p[10001:20000],n.start = 10000,start.innov = innov.p[1:10000])

feed <- c(2:10000)

innov.est <- apply(as.array(feed),1,function(x){a*Y[x-1]})
as.numeric(innov.est) - (innov.p[10002:20000])

hist(Y[101:10000]-rev(Y.est)) # basically zero
hist(Y[102:10000]-(rev(a*Y[101:9999]+innov.p[10102:20000])))


est.array <- MA*(rev(innov.p[(20000-100):(20000)]))

fourth <- 0
for(s in 1:L.max){
  for(t in 1:L.max){
    for(u in 1:L.max){
      for(v in 1:L.max){
        fourth <- fourth+est.array[s]*est.array[t]*est.array[u]*est.array[v]
      }
    }
  }
}



fourth.moment.page <- function(s,u,v,w,snd,frth,a){
  MA <- c(1,ARMAtoMA(a,lag.max=L.max))
  
  
  feed <- notIn(L.max)
  sumD <- matrix(0,ncol=L.max,nrow=L.max)
  for(i in 1:L.max){
    for(j in 1:L.max){
      sumD[i,j] <- sumMA(feed[i,1]-1,feed[i,j]-1,a,L.max)
    }
  }
  
  order <- sort(c(s,u,v,w))
  k <- order[4]-order[1]
  j <- order[3]-order[1]
  i <- order[2]-order[1]
  
  (frth*sum(MA[(1+k):length(MA)]
           *MA[(1+i+k):(length(MA)-i-k)]
           *MA[(1+j+k):(length(MA)-j-k)]
           *MA[1:(length(MA)-k)])
  +snd^2*(sum(sumD[(1+k):L.max,i+j+1])+sum(sumD[(1+i):L.max,k+j+1])+sum(sumD[(1+j):L.max,k+i+1])))
}

#inner wall 39+38+17