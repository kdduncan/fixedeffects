FourthErrEstimation <- function(arP,Snd,omega1,omega2,omega3){
  
  unbiased4 <- (mean(arP^4)-Snd^2*omega2)/omega3
  
  # fourth moment estimation time!
  return(unbiased4) 
}
