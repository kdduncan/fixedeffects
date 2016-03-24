\name{gstat}
\alias{fstat}
\alias{sdf}
\alias{gstat}
\alias{nstat}
\alias{sdf.pop}
\alias{gscale}
\alias{AllStats}
\title{F Statistic for Large K}
\description{\code{fstat} calculates the statistic for the F test and
  \code{sdf} estimates the standard deviation of that statistic.
  \code{gstat} calculates the paper's variation of the F test statistic
  that is valid for large models.  \code{nstat} calculates the normal
  approximation to the F test statistic.  The null
  hypothesis is
  \deqn{E(\code{Y} \mid \code{X.null}, \code{X.alt}) = \code{X.null \%*\% b0} + \varepsilon}
  and the alternative is
  \deqn{E(\code{Y} \mid \code{X.null}, \code{X.alt}) = \code{X.alt \%*\% b1} +
    \varepsilon.}
  The functions \code{fstat}, \code{gstat}, and \code{nstat} are exported, but
  \code{sdf} and \code{sdf.pop} are not.}

\usage{
fstat(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt))
gstat(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt))
nstat(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt))
AllStats(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt))
sdf(Y, X.null, X.alt, P.null = P(X.null), P.alt = P(X.alt))
sdf.pop(Y, X.null, X.alt)}

\arguments{
  \item{Y}{A numeric vector of length \eqn{n}, the dependent variable in the regression.}
  \item{X.null}{An \eqn{n} by \eqn{k_o} numeric matrix containing the regressors under the null.}
  \item{X.alt}{An \eqn{n} by \eqn{k_a} numeric matrix containing the regressors
    under the alternative.  The columns of this matrix should include
    the columns of the matrix \code{X.null}.}
  \item{P.null}{An \eqn{n} by \eqn{n} numeric matrix giving the projection
    onto the columns of \code{X.null}.}
  \item{P.alt}{An \eqn{n} by \eqn{n} numeric matrix giving the projection
    onto the columns of \code{X.alt}.}
}

\details{The projection matrices can be supplied since they're sometimes
  precalculated in my simulations.  \code{gstat} is defined as
  \code{max(1, sdf.pop/sdf) * (fstat - 1) + 1}.}

\value{For \sQuote{\code{fstat}}, \sQuote{\code{gstat}} and
  \sQuote{\code{nstat}}, a single value, the value of the test
  statistic.  For \sQuote{\code{AllStats}}, a vector containing the
  values of \code{fstat}, \code{gstat}, and \code{nstat}.

For \sQuote{\code{sdf}}, a single value, the estimate of the F
statistic's standard deviation.

For \sQuote{\code{sdf.pop}}, a single value, the standard deviation of
the F statistic with normal errors.}

\references{Seber, George A.F. and Lee, Alan J. (2003) \emph{Linear
    Regression Analysis, Second Edition}.  New York: Wiley.}
\author{Gray Calhoun}

\seealso{\code{\link{anova}}, \code{\link{lm}}, \code{\link{ekurtosis}}}
\examples{

n <- 20
Y <- rnorm(n)
X.null <- matrix(rnorm(2*n), n, 2)
X.alt <- cbind(X.null, 1:n)

d <- data.frame(Y, X.alt)

## Compare the fstat to what anova calculates.
## The awkwardness of getting R's F statistic is what
## prompted me to write this function
anova.res <- anova(lm(Y ~ X1 + X2 - 1, d), lm(Y ~ X1 + X2 + X3 - 1, d))[,"F"]

stopifnot(all.equal(anova.res[!is.na(anova.res)],
                    fstat(Y, X.null, X.alt)))

## compare the two statistics:
print(fstat(Y, X.null, X.alt))
print(gstat(Y, X.null, X.alt))
}
\keyword{models}
\keyword{regression}
\keyword{htest}