inverse = function (f, lower = -.99, upper = .99) {
  function (y) uniroot((function (x) f(x) - y), lower = lower, upper = upper)[1]
}