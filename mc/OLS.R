OLS <- function( y, x, tol=1.e-07 ) { 
  qr.x <- qr(x, tol=tol, LAPACK=TRUE) 
  b<-qr.coef(qr.x, y) 
  ## I will need these later, too: 
  ## res<- qr.res(qr.x, y) 
  ## soa[i]<-b[2] 
  ## sigmas[i]<-sd(res) 
  b; 
} 