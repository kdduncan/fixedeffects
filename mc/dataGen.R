dataGen <- function(n,t,a,re){
  # data
  order <- c(length(a),ceiling(max(a)-1),0)
  a <- a-max(0,(ceiling(max(a))-1))
  y <- c()
  innov <- c()
  arP <- c()
  for(i in 1:n){
    innovt <- re(1000+t+1)
    yt <- if (a == 0) {
      innovt[1001:(1000+t)]
    } else{
      arima.sim(n = t, order = order, list(ar = a), innov = innovt[1001:(1000+t+1)], n.start = 1000, start.innov = innovt[1:1000])
    }
    
    y <- c(y,yt[1:t])
    innov <- c(innov,innovt[101:(100+t)])
    
  }
  return(cbind(y,innov))
}
