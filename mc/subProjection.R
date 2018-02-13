subProjection <- function(Z,block){
  # for each individual Z we calculate a projection matrix, and then divide by n
  seq.tmp <- seq(1,length(Z), by = block)
  seq.tmp.end <- seq(block,length(Z), by = block)
  tmp.total <- matrix(0, nrow = block, ncol = block)
  
  for(i in 1:length(seq.tmp)){
    tmp.total <- tmp.total + P(Z[seq.tmp[i]:seq.tmp.end[i]])
  }
  return(tmp.total/length(seq.tmp))
}