inverse = function (f, lower = -1, upper = 1) {
  function (y) uniroot((function (x) f(x) - y), lower = lower, upper = upper)[1]
}
