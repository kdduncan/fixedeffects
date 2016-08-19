N <- c(10,20,30,40,50)

egval <- c()
dets <- c()
for(i in 1:length(N)){
  tmp <- rnorm(N[i],0,1)*diag(N[i])
  for (j in 1:6){
    tmp2 <- rnorm(N[i],0,1)*diag(N[i])
    tmp <- rbind(tmp,tmp2)
  }
  tmp <- t(tmp)%*%tmp
  val <- eigen(tmp, symmetric = TRUE, only.values = TRUE)
  deti <- det(tmp)
  
  egval[i] <- min(val$values)
  dets[i] <- deti
}

## even though the original matrix X doesn't have a determinant (it is not a block matrix)
# each column/row has a non-zero element with probability 1 when we run the "full" model.
# it is only non-invertible when we are taking the inverse with respect to a particular group
# I show this definitively below

# it appears as if in this later case using a generalized inverse is the way to go 
#(Albert 1971 "Moore Penrose Inverse and Regression", 
# and Ben Israel, Thomas N.E. Greville (2001) " Generalized Inverses: Theory and Application" being the suggested points of entry)



egval2 <- c()
dets2 <- c()
for(i in 1:length(N)){
  tmp <- matrix(c(rnorm(N[i],0,1),matrix(0,nrow = N[i], ncol = 5)),nrow = N[i], ncol = 6)
  tmp <- t(tmp)%*%tmp
  val <- eigen(tmp, symmetric = TRUE, only.values = TRUE)
  deti <- det(tmp)
  
  egval2[i] <- min(val$values)
  dets2[i] <- deti
}

