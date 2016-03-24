\name{ekurtosis}
\alias{ekurtosis}

\title{Estimate excess kurtosis}

\description{Estimates the excess kurtosis of the errors in a
  linear regression of \code{y} on {x}.}

\usage{ekurtosis(Y, X, P.X = P(X))}

\arguments{
  \item{Y}{A numeric vector of length \eqn{n}, the dependent variable in the linear regression.}
  \item{X}{An \eqn{n} by \eqn{k} numeric matrix, the design matrix in the linear regression.}
  \item{P.X}{An \eqn{n} by \eqn{n} numeric matrix, the projection matrix \eqn{X(X'X)^{-1}X'}}
}

\details{ Estimates the excess kurtosis of \eqn{\hat e = (I -
  X(X'X)^{-1}X') Y}, under the assumption that the first four moments
  are the same for all elements of \eqn{\hat e}.  The projection matrix
  can be supplied as an optional argument, because it is often already
  calculated in the monte carlo simulations.  The excess kurtossis is
  estimated as
\deqn{n^{-1} \sum_{t=1}^n \frac{\hat{\varepsilon}_{t}/\hat{\sigma}^4 - w_1}{w_2}-3}
with
\deqn{w_1 = n^{-1}\sum_{t=1}^n 6 * \code{P.X}_{tt} - 15 *
  \code{P.X}_{tt}^2 + 12 * \code{P.X}_{tt}^3- 3 * \sum_{s=1}^n
  \code{P.X}_{n,st}^4}
and
\deqn{w_2 = n^{-1}\sum_{t=1}^n 1 - 4 * \code{P.X}_{tt} + 6 *
  \code{P.X}_{tt}^2  - 4 * \code{P.X}_{tt}^3 + \sum_{s=1}^n
  \code{P.X}_{st}^4.}
Please see the paper for justification.}

\value{A single value, the estimate of the excess kurtosis.}

\author{Gray Calhoun}

\examples{
y <- rnorm(100)
x <- cbind(1, rnorm(100))
ekurtosis(y, x)
}

\keyword{regression}
