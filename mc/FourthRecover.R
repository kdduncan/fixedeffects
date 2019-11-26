

Fourth.Recover <- function(ols.null,Snd,ar,t,s,u,v){
  MA <- c(1,ARMAtoMA(ar = ar, lag.max = 3000))
  # now we order t,s,u,v from largest to smallest
  order <- sort(c(t,s,u,v))
  
  A <- (sum(MA[(1+abs(order[4]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[4]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[2])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[2]))])
        +sum(MA[(1+abs(order[2]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[1]))])
        *sum(MA[(1+abs(order[3]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[4]))])
        +sum(MA[(1+abs(order[3]-order[1])):length(MA)]*MA[1:(length(MA)-abs(order[3]-order[1]))])
        *sum(MA[(1+abs(order[2]-order[4])):length(MA)]*MA[1:(length(MA)-abs(order[2]-order[4]))]))
  B <- sum(MA[(1+abs(order[1]-order[4])):length(MA)]
           *MA[(1+abs(order[2]-order[4])):(length(MA)-abs(order[2]-order[1]))]
           *MA[(1+abs(order[3]-order[4])):(length(MA)-abs(order[3]-order[1]))]
           *MA[1:(length(MA)-abs(order[1]-order[4]))])
  mu <- mean(ols.null^4)/B+Snd^2*(3-A/B)
  return(mu)
}