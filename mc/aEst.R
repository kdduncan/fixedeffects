a.est <- function(Y,t,W.null,W.alt){
  n <- length(Y)/t
  ols <- lm(Y ~ W.alt-1)
  ARp <- data.frame(Lead = ols$residuals[-seq(1,(n*t-t+1),by = t)], Lag = ols$residuals[-seq(t,(n*t),by = t)])
  a.coef <- lm(ARp$Lead ~ ARp$Lag-1)
  ExpValueAR.input <- ExpValueAR(t,W.null)
  expInverse <- inverse(function(x) ExpValueAR.input(x), lower = -.99, upper = .99)
  return(tryCatch({as.numeric(expInverse(a.coef$coef[1]))},error=function(e){NA}))
}