# Runge Mittag Leffler

## Axioms
- `exists_poleChain_of_sameComponent` For pole pushing lemma, in `PolePushing.lean:312`
- `enhancedSeparationLemma` For the proving of Runge's theorem, in `Separation.lean:84`
- `weierstrassZeros` Conway's Theorem 5.15 (prescribed zeros on a region), in `Weierstrass.lean:70`

Other than that everything else is formalized

## Exercises of Chapter VII §5 and §6
The solutions of `CA7.pdf` (transcribed into `pdf/sol75.tex` and `pdf/sol76.tex`) are formalized in

- `Ex75.lean` infinite products from scratch (`ProdConverges`, `ProdConvergesAbsolutely`),
  Exercises 1, 2, 5
- `Weierstrass.lean` Theorem 5.15 as an axiom, the vanishing order machinery and the global
  division lemma `exists_analyticOn_mul`
- `Ex75b.lean` Exercises 3, 6, 7, 8
- `Ex75c.lean` Theorem 5.9 for function valued products (`prodFun`, `prodFunLimit`) and Exercise 4
- `Ex75d.lean` Exercise 9
- `Ex75e.lean` Exercise 10 (the logarithmic derivative of a product, via tail products)
- `Ex75f.lean` Exercise 11 (the ideals of `holo G`: divisibility, g.c.d.'s, `vanishingIdeal`,
  maximal and prime ideals)
- `Ex75g.lean` Exercises 12 and 13 (entire functions with prescribed zeros: `sin(pi z / (1 + i))`
  and simple zeros on the Gaussian integers)
- `Ex76.lean` Section 6 Exercises 1-3, from Mathlib's Euler product
- `Ex76w.lean` Section 6 Exercise 4 (Wallis's formula for `pi/2`)

Exercises 11 and 13 use the axiom `weierstrassZeros`, as the handwritten solution does.
