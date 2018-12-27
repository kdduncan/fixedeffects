dataGen <- function(n,t,a,re){
  # data
  order <- c(length(a),ceiling(max(a)-1),0)
  a <- a-max(0,(ceiling(max(a))-1))
  y <- c()
  innov <- c()
  for(i in 1:n){
    innovt <- re(1000)
    innovrslt <- re(t)
    yt <- if (a == 0) {
      innovrslt
    } else{
      arima.sim(n = t, list(ar = a), innov = innovrslt, n.start = 1000, start.innov = innovt)
    }
    
    y <- c(y,yt[1:t])
    innov <- c(innov,innovrslt)
  }
  return(cbind(y,innov))
}
