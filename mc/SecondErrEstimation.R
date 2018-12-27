SecondErrEstimation <- function(arP,omega1){
  
  unbiased2 <- mean(arP^2)/omega1
  
  return(unbiased2)
}