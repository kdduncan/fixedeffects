ExpValueAR <- function(t,Z){
  return(function(ar) solve(toeplitz(ARcovF(ar,1))+deltaG(ar,t,Z))%*%(ARcovFLag(ar,1,1)+deltaA(ar,t,Z)))
}