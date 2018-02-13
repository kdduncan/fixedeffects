subProjectionLast <- function(Z,Zk,Zj,t){
  seq.tmp <- seq(1,length(Z), by = t)
  seq.tmp.end <- seq(t,length(Z), by = t)
  tmp.total <- matrix(0, nrow = t, ncol = t)
  
  seq.Zk.tmp.end <- seq(t-1,length(Z), by = t)
  seq.Zj.tmp.end <- seq(t-1,length(Z), by = t)
  
  for(i in 1:length(seq.tmp)){
    tmp.indv <- Z[seq.tmp[i]:seq.tmp.end[i]]%*%solve(crossprod(Z[seq.tmp[i]:seq.tmp.end[i]]))
    tmp.total <- tmp.total + tmp.indv%*%Zk[seq.tmp[i]:seq.Zk.tmp.end[i]]%*%t(tmp.indv%*%Zj[seq.tmp[i]:seq.Zj.tmp.end[i]])
  }
  return(tmp.total/length(seq.tmp))
}