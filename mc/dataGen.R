dataGen <- function(n,t,a,re){
  # data
  y <- c()
  innov <- c()
  arP <- c()
  for(i in 1:n){
    innovt <- re(t+1)
    yt <- if (a == 0) {
      innovt[2:(t+1)]
    } else{
      arima.sim(n = t+1,  list(ar = a), innov = innovt[2:(t+1)], n.start = 1, start.innov = innovt[1])[1:t]
    }
    errt <- yt[1:t] - P(rep(1,t))%*%yt[1:t]
    y <- c(y,yt[1:t])
    innov <- c(innov,innovt[2:(t+1)])
    
    # final time period "sample" errors    
    arP <- c(arP,errt[t]-a*errt[(t-1)])
  }
  return(data.frame(y,innov,arP))
}