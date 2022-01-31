
snd.boot.ind <- function(x,t,s,u){
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,1]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,1]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  return((length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))
}

ind.mse.pair <- function(x){
  return(x[1]*x[2])
}

snd.boot.mat <- function(x,n,t,s,u){
  
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,1]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,1]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  mat.k.1 <- matrix(0,nrow=n*t,ncol=n*t)
  mat.k.2 <- matrix(0,nrow=n*t,ncol=n*t)
  
  mat.k.1[cbind(t*(ids[,1]-1)+s,t*(ids[,2]-1)+u)] <- 1
  mat.k.2[cbind(t*(ids[,2]-1)+s,t*(ids[,1]-1)+u)] <- 1
  
  A <- matrix(0,nrow = n*t,ncol = n*t)
  seq.1 <- seq(s,n*t,by = t)
  seq.2 <- seq(u,n*t,by=t)
  A[cbind(seq.1,seq.2)] <- 1
  
  P.mid <- (A-(mat.k.1+mat.k.2))
  return(list("rslt" = (length(ids))^{-1}*t(x)%*%P.mid%*%x,"P" = P.mid,"sum" = (length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))) 
}


snd.boot.mat.covar <- function(y,z,beta,n,t,s,u){
  
  x <- y-z%*%beta
  
  # t is how the t dimension
  # \sigma_{s,u} is the term you want to estimate
  
  # genera id pairs. Have to be iid, so sample the length without replacement
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  pair.s <- (x[t*(ids[,1]-1)+s]-x[t*(ids[,2]-1)+s])
  pair.u <- (x[t*(ids[,1]-1)+u]-x[t*(ids[,2]-1)+u])
  
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,1]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,1]-1)+s]*x[t*(ids[,2]-1)+u])
  length(ids[,1])^{-1}*sum(x[t*(ids[,2]-1)+s]*x[t*(ids[,1]-1)+u])
  
  x.p <- cbind(pair.s,pair.u)
  
  mat.k.1 <- matrix(0,nrow=n*t,ncol=n*t)
  mat.k.2 <- matrix(0,nrow=n*t,ncol=n*t)
  
  mat.k.1[cbind(t*(ids[,1]-1)+s,t*(ids[,2]-1)+u)] <- 1
  mat.k.2[cbind(t*(ids[,2]-1)+s,t*(ids[,1]-1)+u)] <- 1
  
  A <- matrix(0,nrow = n*t,ncol = n*t)
  seq.1 <- seq(s,n*t,by = t)
  seq.2 <- seq(u,n*t,by=t)
  A[cbind(seq.1,seq.2)] <- 1
  
  P.mid <- (A-(mat.k.1+mat.k.2))
  return(list("rslt" = (length(ids))^{-1}*t(x)%*%P.mid%*%x,"P" = P.mid,"sum" = (length(ids))^{-1}*sum(apply(x.p,MARGIN = 1, ind.mse.pair)))) 
}

frth.boot.ind <- function(x,t,s,u,v,w){
  
  ids <- matrix(sample(c(1:(length(x)/t)),length(x)/t, replace = FALSE),ncol =2)
  X.s <- x[t*(ids[,1]-1)+s]
  X.u <- x[t*(ids[,1]-1)+u]
  X.v <- x[t*(ids[,1]-1)+v]
  X.w <- x[t*(ids[,1]-1)+w]
  
  Y.s <- x[t*(ids[,2]-1)+s]
  Y.u <- x[t*(ids[,2]-1)+u]
  Y.v <- x[t*(ids[,2]-1)+v]
  Y.w <- x[t*(ids[,2]-1)+w]
  
  snd.su <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.u-Y.u))
  snd.vw <- (length(ids))^{-1}*sum((X.v-Y.v)*(X.w-Y.w))
  snd.sv <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.v-Y.v))
  snd.uw <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.w-Y.w))
  snd.sw <- (length(ids))^{-1}*sum((X.s-Y.s)*(X.w-Y.w))
  snd.uv <- (length(ids))^{-1}*sum((X.u-Y.u)*(X.v-Y.v))
  
  frth.pooled <- (floor(length(ids)))^{-1}*sum((X.s-Y.s)*(X.u-Y.u)*(X.v-Y.v)*(X.w-Y.w)-2*(snd.su*snd.vw+snd.sv*snd.uw+snd.sw*snd.uv))
  
  return(frth.pooled)
}

mu.var <- function(n,t,s,u,v,w,frth.indices,frth.est,omega.est,P.star){
  rowNum <-  which(apply(frth.indices, 1, function(x) identical(as.numeric(x[1:4]), c(s,u,v,w))))

  i <- 1:n
  
  return((frth.est[rowNum]-omega.est[s,u]*omega.est[v,w]-omega.est[s,v]*omega.est[u,w]-omega.est[s,w]*omega.est[u,v])*sum(P.star[t*(i-1)+s,t*(i-1)+u]*P.star[t*(i-1)+v,t*(i-1)+w]))
}

sigma.var <- function(n,t,s,u,v,w,omega.est,P.star){
  
  ind1 <- seq(1,n,by = 1)
  ind2 <- seq(1,n,by = 1)
  
  ind <- expand(data.frame(ind1,ind2), ind1,ind2)
  
  (sum(apply(ind,1,function(x){ (omega.est[s,u]*omega.est[v,w]*P.star[t*(x[1]-1)+s,t*(x[1]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[2]-1)+w]
                                 +omega.est[s,v]*omega.est[u,w]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[1]-1)+v,t*(x[2]-1)+w]
                                   +omega.est[s,w]*omega.est[v,w]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[1]-1)+w]) })))
}

varest <- function(n,t,frth.indices,frth.est,omega.est,P.star){
  
  omega.est <- matrix(omega.est,ncol=t,nrow=t)
  
  return(sum(apply(frth.indices,1,function(x){mu.var(n,t,x[1],x[2],x[3],x[4],frth.indices,frth.est,omega.est,P.star)+sigma.var(n,t,x[1],x[2],x[3],x[4],omega.est,P.star)})))
  
}

sigma.var.sym <- function(n,t,s,u,v,w,omega.est,P.star){
  
  ind1 <- rep(1,n)
  ind2 <- seq(1,n,by = 1)
  
  ind <- cbind(ind1,ind2)
  
  (sum(apply(ind,1,function(x){ n*(omega.est[s,u]*omega.est[v,w]*P.star[t*(x[1]-1)+s,t*(x[1]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[2]-1)+w]
                                   +omega.est[s,v]*omega.est[u,w]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[1]-1)+v,t*(x[2]-1)+w]
                                   +omega.est[s,w]*omega.est[v,w]*P.star[t*(x[1]-1)+s,t*(x[2]-1)+u]*P.star[t*(x[2]-1)+v,t*(x[1]-1)+w]) })))
}

mu.var.sym <- function(n,t,s,u,v,w,frth.indices,frth.est,omega.est,P.star){

  rowNum <-  which(apply(frth.indices, 1, function(x) identical(x[1:4], c(s,u,v,w))))

  
  return((frth.est[rowNum]-omega.est[s,u]*omega.est[v,w]-omega.est[s,v]*omega.est[u,w]-omega.est[s,w]*omega.est[u,v])*n*P.star[s,u]*P.star[v,w])
}

varest.sym <- function(n,t,frth.indices,frth.est,omega.est,P.star){
  
  frth.indices <- as.matrix(frth.indices)
  
  omega.est <- matrix(omega.est,ncol=t,nrow=t)
  
  sum(apply(frth.indices,1,function(x){mu.var.sym(n,t,x[1],x[2],x[3],x[4],frth.indices,frth.est,omega.est,P.star)+sigma.var.sym(n,t,x[1],x[2],x[3],x[4],omega.est,P.star)}))
  
}
