# functions for y
re2 <- function(n) rexp(n) - 1

P <- function(x,...) {
  QR <- qr(x,...)
  tcrossprod(qr.Q(QR)[, QR$pivot[seq_len(QR$rank)], drop = FALSE])
}

mcdesign <- expand.grid(n = c(100, 200, 500),
                        x = c("norm", "cauchy"),
                        e = c("rt", "re2"),
                        edf = c(5, 30),
                        G = c(.1, .25, .5),
                        k = c(10),
                        nrest = c("t(e)%*%px%*%e", "t(e)%*%px%*%e%*%t(e)%*%px%*%e"), stringsAsFactors = FALSE)
mcdesign$edf <- ifelse(mcdesign$e != "rt", NA, mcdesign$edf)
mcdesign <- unique(mcdesign)
row.names(mcdesign) <- seq_along(mcdesign$n)

domc <- function(mcdesign, nsim) {
  do.call(rbind, lapply(seq_along(mcdesign$n), function(i) {
    simavg <- rowMeans(with(mcdesign[i,], replicate(nsim, {
      rx <- eval(parse(text = paste("r", x, sep = ""))) # rnorm or rcauchy gives draws from the distribution
      px <- eval(parse(text = paste("p", x, sep = ""))) # pnorm gives distribution function
      re <- eval(parse(text = if (is.na(edf)) {e} else {paste("function(n)", e, "(n,", edf, ")")}))
      k <- k
      G <- n*G
      nrst <- eval(parse(text = nrest)) # nrest
      rpval(n, rx, px, re, G, k, nrst) #rpval...
    })) < size)
    data.frame(mcdesign[i,], stat = names(simavg), r.prob = simavg, row.names = seq_along(simavg))
  }))}

rpval <- function(n, rx, px, re, G, k, nrst, het){
  e  <- if(het) {
    re(n) * (1 + px(x[,2]))
  } else re(n)
  
  G <- n*.2
  x <- matrix(10*n*G, nrow = n, ncol = G*10)
  px <- P(x)
}


# t(e)%*%e = 95.71592 // .1*.95.71
t(e)%*%px%*%e

t(e)%*%px%*%e%*%t(e)%*%px%*%e

t(e)%*%px%*%e / t(e)%*%px%*%e%*%t(e)%*%px%*%e





mean <- 1/n*sum(e)
var <- 1/n*sum(e*e) # Hadarmard products!!!!
skew <- 1/n*sum(e*e*e)
kurt <- 1/n*sum(e*e*e*e)

# eG <- split(e, ceiling(seq_along(e)/G))
# names(eG) <- c("eg1","eg2","eg3","eg4","eg5")

# for(i in 1:length(eG)){
#  ##first extract the object value
#  tempobj=eG[[i]]
#  ##now create a new variable with the original name of the list item
#  eval(parse(text=paste(names(eG)[[i]],"= tempobj")))
#}

varcov <- matrix(, nrow = n, ncol = n)
for (i in 1:n){
  varcov[,i] <- e*e[i]
}
varcovnoD <- varcov - diag(varcov)*diag(n)
var2 <- 1/n*sum(diag(varcov))+1/(n*(n-1))*sum(rowSums(varcovnoD)) # this feels like a copout answer

#alternative method for variance
test <- e%*%t(e)
1/n*sum(diag(test))

third <- matrix(,nrow = n, ncol = n)
for (i in 1:n){
  for (j in 1:n){
    third[i,j] <- varcov[i,j]*e[i]
  }
}
thirdnoD <- third - diag(third)*diag(n)
skew2 <-  1/n*sum(diag(third))+1/(n*(n-1))*sum(rowSums(third))

forth <- matrix(,nrow = n, ncol = n)
for (i in 1:n){
  for (j in 1:n){
    forth[i,j] <- third[i,j]*e[i]
  }
}
forthnoD <- forth - diag(forth)*diag(n)
kurt2 <- 1/n*sum(diag(forth))+1/(n*(n-1))*sum(rowSums(forth))

