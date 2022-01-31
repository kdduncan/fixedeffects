n <- 500
s <- 3

x <- runif(n*s,0,1)
e <- rnorm(n*s)
y <- x*.5+e

W.alt <- diag(n) %x% rep.int(1,s)
W.null <- matrix(1,nrow = n*s, ncol = 1)
P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt-P.null

W.alt.tmp <- diag(n/2) %x% rep.int(1,s)
W.null.tmp <- matrix(1,nrow = n/2*s, ncol = 1)
P.alt.tmp <- P(W.alt.tmp)
P.null.tmp <- P(W.null.tmp)
P.star.tmp <- P.alt.tmp-P.null.tmp

snd.index <- expand.grid(c(1:s),c(1:s))

nobs <- length(n*s)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

ols.alt <- lm(y ~ x+W.alt)
ols.null <- lm(y~W.null)

Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.null,s,x[1],x[2])}))
Omega.gr <- sapply(Omega.gr.all, "[[", 1)

//
  
  
  
  
  # generate data and ar.est
  
n <- 1000
s <- 3
a <- 0
re <- rnorm

x <- runif(n*s,0,1)

#W.alt <- cbind(x, diag(n) %x% rep.int(1,s))
#W.null <- cbind(x, matrix(1,nrow = n*s, ncol = 1))
W.alt <- diag(n) %x% rep.int(1,s)
W.null <- matrix(1,nrow = n*s, ncol = 1)

P.alt <- P(W.alt)
P.null <- P(W.null)
P.star <- P.alt-P.null

W.alt.tmp <- diag(n/2) %x% rep.int(1,s)
W.null.tmp <- matrix(1,nrow = n/2*s, ncol = 1)
P.alt.tmp <- P(W.alt.tmp)
P.null.tmp <- P(W.null.tmp)
P.star.tmp <- P.alt.tmp-P.null.tmp

snd.index <- expand.grid(c(1:s),c(1:s))

nobs <- length(n*s)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

ar <- NA

while(is.na(ar)){
  Y <- dataGen(n,s,a,re)[,1]
  ar <- a.est(Y,s,W.null,W.alt)
}

# required norm terms
nobs <- length(Y)
nreg <- ncol(W.alt)
nrst <- nreg - ncol(W.null)

# calculate relevant moments
# need sigma_gr mu_gr
# matrix representation of Sigma_ar %*% P*
snd.index <- expand.grid(c(1:s),c(1:s))

sigma.true <- mean(re(1000000)^2)
MA.true <- c(1,ARMAtoMA(ar = a, lag.max = 3000))
Omega.true <- apply(snd.index, MARGIN = 1,function(x){a.fast.single(sigma.true,s,x[1],x[2],MA.true)})

ols.alt <- Y - crossprod(P.alt,Y)
ols.null <- Y - crossprod(P.null, Y)

omega <- OmegaCalcSymmetric(n,s,ar,P.alt)
arP <- ols.alt[seq(s,n*s,by = s)] - ar*ols.alt[seq(1,(n*s-s+1),by = s)]

sigma.est.null <- SecondErrEstimation(arP,omega[1])
#mu.est.correction <- FourthErrEstimation(arP,sigma.est.correction,omega[1],omega[2],omega[3])
  
#sigma.est.null <- (n*t)/(n*t-1)*mean(ols.null^2)*(1-ar^2)
#mu.est.null <- (n*t)/(n*t-3)*Fourth.Recover(ols.null,sigma.est.null,ar,1,1,1,1)


# second moment ar
Omega.ar <- sigma.est.null*array(VarCov(s,ar))

# second moments group
snd.boot.mat.covar(y,0,0,)
Omega.gr.all <- replicate(1,apply(snd.index, MARGIN = 1, function(x) { snd.boot.mat(ols.alt,n,"t" = s,u = x[1],s = x[2])}))
Omega.gr <- sapply(Omega.gr.all, "[[", 1)

Omega.tr.mat <- matrix(Omega.true,nrow=s,ncol=s)
Omega.ar.mat <- matrix(Omega.ar,nrow=s,ncol=s)
Omega.gr.mat <- matrix(Omega.gr,nrow=s,ncol=s)

Sigma.tr <-  diag(n)%x% Omega.tr.mat
Sigma.ar <-  diag(n)%x% Omega.ar.mat
Sigma.gr <-  diag(n)%x% Omega.gr.mat

mean.tr.target <- sum(diag(Sigma.tr%*%(P.star)/nrst))
mean.ar.target <- sum(diag(Sigma.ar%*%(P.star)/nrst))
mean.gr.target <- sum(diag(Sigma.gr%*%(P.star)/nrst))

Wald.ols.tr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.tr.target))
Wald.ols.ar <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.ar.target))
Wald.ols.gr <- nrst^(1/2)*(drop(((crossprod(ols.null)-crossprod(ols.alt))/(nrst))-mean.gr.target))
