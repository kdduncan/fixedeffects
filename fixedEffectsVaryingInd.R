
setwd("~/papers/fixedeffects")

sapply(list.files(pattern="[.]R$", path="~/papers/fixedeffects/mc", full.names=TRUE), source)


##########################
### Required Functions ###
##########################

ind.anni <- function(x){
  i <- x[1]
  t <- x[2]
  z <- x[3:(3+t)]
  return(diag(t)-P(z[1:t]))
}

total.anni <- function(dat){
  i <- dat[1]
  t <- dat[2]
  y <- dat[3:(2+t)]
  x <- dat[(3+t):(2+2*t)]
  z <- dat[(3+2*t):(2+3*t)]
  M <- diag(t)-P(z[1:t])
  return(rbind(M%*%y,M%*%x))
}

avg.anni <- function(dat){
  i <- dat[1]
  t <- dat[2]
  y <- dat[3:(2+t)]
  x <- dat[(3+t):(2+2*t)]
  M <- matrix(dat[(3+2*t):(2+2*t+t^2)],nrow = t, ncol = t, byrow = TRUE)
  return(rbind(M%*%y,M%*%x))
}

###################
### Comparisons ###
###################



#################################################################################
### fixed effects regression with z same across individuals, same coefficient ###
#################################################################################
n <- 1000
t <- 3
ids <- rep(1:n, each=t)
tids <- rep(1:3,n)
e <- rnorm(n*t)
x <- rexp(n*t)-1
z <- rep(rgamma(t,1),n)
y <- 10+2*z+.5*x+e

feed <- as.matrix(data.frame(c(1:n),t,matrix(y,nrow = n, byrow = TRUE),matrix(x,nrow=n,byrow=TRUE),matrix(z,nrow = n, byrow = TRUE)))

rslt <- apply(feed,MARGIN = 1, total.anni)
y.anni <- matrix(rslt[1:3,], nrow= n*t)
x.anni <- matrix(rslt[4:6,], nrow= n*t)
reg1.fe <- lm(y.anni ~ x.anni)

###################################################################################
### fixed effects regression with z varies across individuals, same coefficient ###
###################################################################################

nsim <- 1000
rslt.coef <- c(1:nsim)
for(i in 1:nsim){
  n <- 1000
  t <- 3
  ids <- rep(1:n, each=t)
  tids <- rep(1:3,n)
  e <- rnorm(n*t)
  #joint <- rnorm(n*t)
  z <- rep(rgamma(t,1),n)#+.5*joint
  x <- rexp(n*t)-1+.5*z+.75*z
  y <- 10+2*z+.5*x+e
  
  feed <- as.matrix(data.frame(c(1:n),t,matrix(y,nrow = n, byrow = TRUE),matrix(x,nrow=n,byrow=TRUE),matrix(z,nrow = n, byrow = TRUE)))
  
  rslt <- apply(feed,MARGIN = 1, total.anni)
  y.anni <- matrix(rslt[1:3,], nrow= n*t)
  x.anni <- matrix(rslt[4:6,], nrow= n*t)
  reg1.fe <- lm(y.anni ~ x.anni)
  
  rslt.coef[i] <- reg1.fe$coef[2]
}

# works with same Z's
# works with same Z's plus random noise (independent of x)
# breaks down when Zi depends on Xi !!!!!!!!!!!!
# breaks down when Zi and Xi depend on an underlying RV
# works when Xi depends on Z

# why does it break down in this case? Either way, this clearly invalidates my research design


# discrete z's
nsim <- 1000
rslt.coef <- c(1:nsim)
for(i in 1:nsim){
  n <- 1000
  t <- 3
  ids <- rep(1:n, each=t)
  tids <- rep(1:3,n)
  e <- rnorm(n*t)
  x <- rexp(n*t)-1
  z <- rpois(n*t,1)
  y <- 10+2*z+.5*x+e
  
  feed <- as.matrix(data.frame(c(1:n),t,matrix(y,nrow = n, byrow = TRUE),matrix(x,nrow=n,byrow=TRUE),matrix(z,nrow = n, byrow = TRUE)))
  
  rslt <- apply(feed,MARGIN = 1, total.anni)
  y.anni <- matrix(rslt[1:3,], nrow= n*t)
  x.anni <- matrix(rslt[4:6,], nrow= n*t)
  reg1.fe <- lm(y.anni ~ x.anni)
  
  rslt.coef[i] <- reg1.fe$coef[2]
}

