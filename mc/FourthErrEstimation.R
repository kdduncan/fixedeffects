FourthErrEstimation <- function(arP,Snd,omega1,omega2,omega3){
  
  fourthMerror <- (length(arP))^{-1}*sum(arP^4)
  
  unbiased4 <- (fourthMerror-Snd^2*omega2)/omega3
  
  # fourth moment estimation time!
  return(unbiased4) 
}