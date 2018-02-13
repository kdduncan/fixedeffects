subProjectionLag <- function(Z,Zk, t){
  seq.tmp <- seq(1,length(Z), by = t)
  seq.tmp.end <- seq(t,length(Z), by = t)
  tmp.total <- matrix(0, nrow = t-1, ncol = t)
  
  seq.Z.tmp.end <- seq(t-1,length(Z), by = t)
  
  for(i in 1:length(seq.tmp)){
    tmp.indv <- solve(crossprod(Z[seq.tmp[i]:seq.tmp.end[i]]))
    tmp.total <- tmp.total + Zk[seq.tmp[i]:seq.Z.tmp.end[i]]%*%tmp.indv%*%t(Z[seq.tmp[i]:seq.tmp.end[i]])
  }
  return(tmp.total/length(seq.tmp))
}