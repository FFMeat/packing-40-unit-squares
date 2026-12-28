# Software and sources

## Software

As far as known, this repository contains no code of other projects. It uses:

| Software | Licence | Use |
| --- | --- | --- |
| [Lean 4](https://github.com/leanprover/lean4), 4.36.0 | Apache-2.0 | proof checker and compiler, installed by the reader |
| [Mathlib](https://github.com/leanprover-community/mathlib4), commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and the packages it needs | Apache-2.0 | mathematical library, fetched by `lake` |
| `leanchecker`, `leanexport`, `nanoda_bin` | see the Lean toolchain, with which they come | optional second checks, [kernel.py](kernel.py) |

The compiled files in [results/](results/) were made by Lean from the sources here.

A comparison of version 1.0 with the program files of the seven repositories linked below (12 equal words or signs in a row) found only ordinary phrases of the languages and lists of consecutive numbers. The repository on 38 squares was read in part. Such a comparison can not prove where code comes from.

## Ideas

| Source | What this proof owes to it |
| --- | --- |
| F. Göbel, 1979, see [the record for 40 squares](https://squaremath.org/cases/40.html) | the packing |
| Michael Lingzhi Li, [26 squares](https://github.com/MichaelLLi/packing-26-unit-squares) (MIT) | every square owns an interior mark, and the cases are the sets of marks not owned |
| wlo2, [27 squares](https://github.com/wlo2/s27-exact-proof) and [31 squares](https://github.com/wlo2/s31-exact-proof) | exact rational marks in staggered rows, the case division with them |
| Migael Strydom, [19 squares](https://github.com/migaelstrydom/s19-square-packing/blob/v1.1/PROOF.md) (Apache-2.0) | enclosing all positions of a square for intervals of its angle |
| Joost de Winter, [20 squares, Geometry, sections 3 and 4](https://github.com/JoostdeWinter/square-packing/blob/main/s20_proof/Geometry.md) (MIT) | the estimate of the half width of a square over an interval of angles, on which the test for pairs rests. The mathematics was adapted, the program is new |
| Poojan Vachharajani, [38 squares](https://github.com/pj-mathematician/square-packing-proofs) (Apache-2.0), [request 1375](https://github.com/jlevy/squares/issues/1375) | published on 2026-12-23, read before the search for 40 began. It also uses 45 marks and a search proved correct in Lean, and was one of the two models for settling many cases with one group. The other was the earlier proof for [28 squares](https://github.com/FFMeat/packing-28-unit-squares) |
| [The Squares Project](https://squaremath.org/) | the record of what is known |

The [bounds for 41 and 42 squares by Yubin Kim](https://github.com/jlevy/squares/issues/1373) ([program](https://github.com/ybkim95/squares-lower-bounds)) use 45 marks in rows of the same lengths. The numbers of cases given there (37,526 and 3,611) served as a check of the way of counting here. The marks here have their own spacing, computed for this side.

The verified search was first written for the proof of [28 squares](https://github.com/FFMeat/packing-28-unit-squares) and has been adapted to 45 marks.
