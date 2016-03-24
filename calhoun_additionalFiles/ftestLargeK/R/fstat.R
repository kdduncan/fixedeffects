fstat <-
function(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt)) {
  dim(Y) <- NULL
  X.null <- as.matrix(X.null)
  X.alt <- as.matrix(X.alt)
  
  nobs <- length(Y)
  nreg <- ncol(X.alt)
  nrst <- nreg - ncol(X.null)

  e.null <- Y - crossprod(P.null, Y)
  e.alt  <- Y - crossprod(P.alt,  Y)

  drop(((crossprod(e.null) - crossprod(e.alt))/nrst) / (crossprod(e.alt)/(nobs-nreg)))
}

