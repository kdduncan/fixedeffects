VarCov <- function(t,a){
  return(toeplitz(ARcovF(a, lag.max = t)))
}