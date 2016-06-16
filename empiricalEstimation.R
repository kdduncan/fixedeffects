
n <- 5000
e <- rnorm(n)
G <- n*.2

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

