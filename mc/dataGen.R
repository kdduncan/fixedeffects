dataGen <- function(n,t,a,re){
  # data
  y <- c()
  innov <- c()
  arP <- c()
  for(i in 1:n){
    innovt <- re(100+t+1)
    yt <- if (a == 0) {
      innovt[101:(100+t+1)]
    } else{
      arima.sim(n = t,  list(ar = a), innov = innovt[101:(100+t+1)], n.start = 100, start.innov = innovt[1:100])
    }
    errt <- yt[1:t] - P(rep(1,t))%*%yt[1:t]
    y <- c(y,yt[1:t])
    innov <- c(innov,innovt[101:(100+t)])
    
    # final time period "sample" errors    
    arP <- c(arP,errt[t]-a*errt[(t-1)])
  }
  return(data.frame(y,innov))
}