# The smallest square that holds 40 unit squares

A proof in Lean 4 that the least side is

$$s(40)=4+2\sqrt2=6.8284271\ldots$$

Each unit square may be moved and turned freely. The squares may touch, their interiors must be disjoint. The packing was found by [F. Göbel in 1979](https://squaremath.org/cases/40.html). New here is that no smaller square is possible, and, since version 1.1, that this packing is the only one.

![The packing of 40 unit squares](figures/packing.svg)

## The theorem

[`lean/Main40.lean`](lean/Main40.lean):

```lean
theorem Packing40.squares_in_squares_40 : IsLeast {L : ℝ | Fits L} (4+2*Real.sqrt 2)
theorem Packing40.fits_iff_le (L : ℝ) : Fits L ↔ 4+2*Real.sqrt 2 ≤ L
```

`Fits L` is defined in [`lean/Statement40.lean`](lean/Statement40.lean) with nothing but notions of Mathlib:

```lean
def place (o : ℝ × ℝ) (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (o.1 + x.1 * Real.cos θ - x.2 * Real.sin θ, o.2 + x.1 * Real.sin θ + x.2 * Real.cos θ)
def square (o : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) := place o θ '' (Icc 0 1 ×ˢ Icc 0 1)
def board (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 L
def Fits (L : ℝ) : Prop :=
  ∃ (o : Fin 40 → ℝ × ℝ) (θ : Fin 40 → ℝ),
    (∀ i, square (o i) (θ i) ⊆ board L) ∧
    ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i))) (interior (square (o j) (θ j)))
```

There is no `sorry`, no additional axiom written into the sources and no hypothesis left. [PROOF.md](PROOF.md) explains the argument for readers.

## The packing is the only one

If 40 unit squares with disjoint interiors lie in a square of side $4+2\sqrt2$, they are the 40 squares of Göbel's packing. Only the numbering can differ:

```lean
theorem Packing40.unique {o o' : Fin 40 → ℝ × ℝ} {θ θ' : Fin 40 → ℝ}
    (p : Arrangement o θ) (q : Arrangement o' θ') :
    ∃ f : Fin 40 ≃ Fin 40, ∀ i, square (o i) (θ i) = square (o' (f i)) (θ' (f i))
```

`Arrangement o θ` says that the squares `square (o i) (θ i)` lie in `board (4+2*Real.sqrt 2)` and that their interiors are disjoint in pairs, as in `Fits`. The proof uses the large search of the first theorem and needs no new computation. [uniqueness/](uniqueness/) contains it, in words and in Lean.

## What has to be trusted

The theorem depends on 2,649 axioms, listed in [results/axioms.txt](results/axioms.txt). Three are the usual ones of Lean (`propext`, `Classical.choice`, `Quot.sound`). The other 2,646 come from `native_decide`: each says that one closed yes-or-no computation returned `true`. 2,641 belong to the large search, 4 to the known packing, 1 to the test that no case is missing. **So the proof trusts the compiler of Lean and the computer that ran it, not only the kernel.** Everything else, including the correctness of the search program and the packing itself, is proved with the three usual axioms only.

The theorem that the packing is the only one depends on exactly the same axioms. No one outside this project has reviewed the proofs yet.

## Check it

You need git, [elan](https://github.com/leanprover/elan) (it installs Lean 4.36.0), Python 3.9 or later, and about 11 GB of disk for Lean and Mathlib. The first three lines download from the network, the checks themselves do not.

```sh
git clone https://github.com/FFMeat/packing-40-unit-squares
cd packing-40-unit-squares
cd lean && lake exe cache get && cd ..
python3 check.py quick
```

| Command | What it does | Time |
| --- | --- | --- |
| `python3 check.py quick` | Compiles the whole proof except the large search. Proves: *if the search closes for the 54,235 listed groups, then 4+2√2 is the least side.* Compares the statement with a second copy written only in Mathlib terms, and the axioms | 5 to 14 minutes with one process, depending on the computer and its load |
| `python3 check.py sample 4` | Also computes 4 random modules of the large search, compares them byte for byte with the recorded ones, takes the other modules from [results/](results/) and compiles the final theorem | the time of `quick`, then usually 3 to 8 minutes for each module, for a few up to an hour |
| `python3 check.py full --jobs 12` | Computes all 2,641 modules and compiles the final theorem | about 220 to 260 processor hours. The second run took 13 hours with 12 to 20 processes |

`--jobs` sets the number of processes for the large search, each needs about 0.5 GB of memory. The modules that load Mathlib need up to 4.2 GB each (including the mapped files of Mathlib). Two of them run at a time, `--general` changes this.

After a stop `quick` and `full` go on with the same command. This trusts the compiled files and the notes in the work folder. To compute everything again, take a new folder with `--work`. `sample` draws new modules with every call, unless `--seed` names the sample. It does not check the modules again that it takes from the archive. Only `full` computes everything: next to each compiled file a note says from what it was made and whether it was computed there, and `full` computes all others itself, also in a folder that `sample` has used (`--work`).

After `sample` or `full` two more checks can be run on the result, `python3 kernel.py work/sample` (or `work/full`). They are described in [results/README.md](results/README.md), with the records of all runs. `python3 uniqueness/check.py work/sample` checks that the packing is the only one, see [uniqueness/README.md](uniqueness/README.md#check-it). The large search was computed twice completely, with the same 2,641 files byte for byte. Both runs were started with a separate script. The command `full` has not yet computed the whole search itself. It was tested to its end with the files of the second run put in place of the large search.

## Files

| Path | Content |
| --- | --- |
| [PROOF.md](PROOF.md) | the proof in words and pictures |
| [lean/](lean/) | the Lean sources, see [lean/README.md](lean/README.md) |
| [uniqueness/](uniqueness/) | the proof that the packing is the only one, its Lean sources and its check |
| [lean/groups/groups.txt](lean/groups/groups.txt) | the input of the large search. Not trusted, Lean checks that it is complete |
| [check.py](check.py), [kernel.py](kernel.py) | start Lean and compare the results |
| [generate.py](generate.py) | writes the modules of the large search and the last step from the list of groups |
| [results/](results/) | axioms, logs, hashes and the compiled modules of the large search |
| [THIRD_PARTY.md](THIRD_PARTY.md) | software used and where the ideas come from |

## Credit

Credit handle: **FFMeat**. The packing is by F. Göbel (1979). The method rests on ideas that Michael Lingzhi Li, wlo2, Migael Strydom and Joost de Winter published for other numbers of squares, and uses groups of cases as the proof for 38 squares by Poojan Vachharajani does. [THIRD_PARTY.md](THIRD_PARTY.md) says what comes from whom.

**Use of AI.** The argument, the code, the checks and this text were produced by AI systems under the direction of FFMeat. The correctness of the result rests on the verification in Lean.

Licence: [MIT](LICENSE).
