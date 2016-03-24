(TeX-add-style-hook "empirics"
 (lambda ()
    (LaTeX-add-bibliographies
     "AllRefs")
    (TeX-add-symbols
     "urltilde")
    (TeX-run-style-hooks
     "hyperref"
     "natbib"
     "geometry"
     "latex2e"
     "art10"
     "article")))

