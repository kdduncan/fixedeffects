estimation <- function(n,T,e){
  err <- matrix(e, nrow = n, ncol = T, byrow = TRUE)
  err2 <- err^2
  
  # estimation for the serial dependence terms from residuals
  aT <- c(1:T) 
  for (i in 1:T){
    aT[i] <- 1/(n*(T-i+1))*sum(err2[,i:T]*err2[,1:(T-i+1)])
  }
  
  # estimation of the matrix A...
  # this part is a bitch, and not sure if there is a "fast" way to impelement it!!!
}


n <- 100
e <- rnorm(n)
T <- 10 # have to care about the DIRECTION of T

test <- estimation(n,T,e)

