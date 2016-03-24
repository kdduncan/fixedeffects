\name{P}
\alias{P}
\concept{Projection Matrix}
\title{Projection Matrix}
\description{Returns the projection matrix on to the columns of its
  argument.  This function is not exported (i.e. it is unavailable
  outside the package).}
\usage{P(x,...)}
%- maybe also 'usage' for other objects documented here.
\arguments{
  \item{x}{An \eqn{n} by \eqn{k} matrix.}
  \item{\dots}{Additional arguments passed to \code{\link{qr}}.}
}
\details{Returns the n by n matrix projection matrix,
  \eqn{X(X'X)^{-1}X'}, using the QR decomposition.  This function
  should be reliable even when \code{X} has linear dependent columns or
  nearly linear dependent columns.}
\value{An \eqn{n} by \eqn{n} matrix.}
\author{Gray Calhoun}

\references{Seber, George A.F. and Lee, Alan J. (2003) \emph{Linear
    Regression Analysis, Second Edition}.  New York: Wiley.}
\seealso{\code{\link[=dpoMatrix-class]{dpoMatrix}}, \code{\link{qr}}}
\examples{
k <- 75
n <- 200
X <- cbind(1, matrix(rnorm((k-1) * n), n, k-1))

P <- ftestLargeK:::P ## Necessary since the function isn't exported.

## Check that P(X) is idempotent
stopifnot(all.equal(P(X), crossprod(P(X))))

## Check that P works with linear dependence
stopifnot(all.equal(P(X), P(cbind(X, 0))))

## Check for an old bug:
## does the column order matter with linear dependence? (It shouldn't.)
x <- rnorm(10)
stopifnot(all.equal(P(cbind(x, 1, 1)), P(cbind(1, x, 1))))
}

\keyword{array}
\keyword{regression}
