SecondErrEstimation <- function(arP,omega1){
  
  
  # second moment error correction
  secondMerror <- (length(arP))^{-1}*sum(arP^2)
  
  unbiased2 <- secondMerror/omega1
  
  return(unbiased2)
}