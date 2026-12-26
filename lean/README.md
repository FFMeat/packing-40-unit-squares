# Lean sources

`lake exe cache get && lake build` compiles the general part, that is `Statement40` and everything below it. The large search needs compiled code and is started by [../check.py](../check.py).

Some names come from earlier work of the same project: `Sq29` is the namespace of a study of 29 squares, from which these files were taken. Nothing about 29 squares is used. The names were kept because they are part of the compiled files whose hashes are recorded in `../results`.

| Files | Content |
| --- | --- |
| `Statement40` | the statement, its translation to tiles with centre and axis, the theorem with the finite checks as hypotheses |
| `Main40` | the theorem. It imports `Full40`, which `check.py` writes together with `Runs/` and `Parts/` |
| `Finish`, `Forty40` | from the marks to all packings, all finite checks as hypotheses, then with the four known cases done |
| `Sq29/Plane`, `Separation`, `Axes`, `Interface` | tiles, disjoint interiors, one of the four side directions separates |
| `CoverCells`, `CoverSmall`, `Cover`, `Sq29/Global/` | the covering lemma, the nearest mark, from real positions to the data of the search |
| `Sq29/Integer` to `Sq29/Batch`, `Group` | the search. Pure computation without Mathlib |
| `Sq29/*Sound`, `Sq29/Arithmetic` and others, `Settled` | its correctness |
| `BoxSearch`, `BoxSound`, `Known/` | the search that ends in the ten boxes, and the four known cases |
| `Sets`, `Mirrors` | the test that no case is missing, the reflections |
| `Wide*`, `Ten`, `Probe`, `Elbow`, `Gate` and others | the theorem on ten tiles (`WideResult`) and the packing (`Reference`) |
| `groups/groups.txt` | one line for each module of the large search: name, grid, limit of nodes, groups |

A group is a number whose bit `i` is set if mark `i` is owned. The marks are numbered as in the figure of [../PROOF.md](../PROOF.md).
