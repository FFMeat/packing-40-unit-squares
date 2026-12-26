# Records

| File | Content |
| --- | --- |
| `axioms.txt` | the 2,649 axioms of `Packing40.squares_in_squares_40`, as Lean prints them, sorted |
| `sources.sha256` | SHA-256 of the sources of the large search |
| `modules.sha256` | SHA-256 of the 2,641 compiled modules of the large search |
| `modules.tar.xz` | these modules. `check.py sample` takes from here what it does not compute |
| `first-run-linux.log` | 2,598 modules on Linux (x86-64), 25 December 2026, with the seconds for each |
| `first-run-mac.log` | the other 43 modules on macOS (ARM) |
| `second-run-linux.log` | the second run of all 2,641 modules, with the seconds for each |
| `kernel-linux.log` | `check.py sample` and `kernel.py` on Linux, with the scripts as they are here. Paths shortened |
| `quick-linux.log` | `check.py quick` on a new Linux, with an earlier version of the script |

## Runs

Lean 4.36.0 always. All modules that were compiled on both systems have the same bytes: the 43 modules that the first run computed on the Mac, and the random ones named below.

Both full runs used the sources that are listed in `sources.sha256`: `Group.lean`, the nine files that it imports, and the groups in `groups.txt`. The SHA-256 of this list is `350fa165807269040a38d34017416d8e70e997514b310c475ac0e4e7dc2786e2`. The 2,641 small modules that `check.py` writes from `groups.txt` are the same, byte for byte, as those of the two runs.

| Run | Result |
| --- | --- |
| First run of the large search, 25 December 2026, 255 processor hours on Linux and 43 modules on the Mac | all 2,641 modules accepted, none refused |
| 8 random modules of the Linux run again on the Mac | same bytes |
| Final theorem, twice from an empty folder with the recorded modules | accepted, the 2,649 axioms, same bytes |
| Second run of all 2,641 modules from the sources, on Linux | all 2,641 accepted, none refused, every file has the recorded bytes. 25 December 2026 23:37 to 26 December 12:22, 12 to 20 processes, 217 processor hours, longest module 38 minutes, `second-run-linux.log`. It was started with a separate script from the same sources, not with `check.py full`. That `check.py` writes the same 2,641 sources was compared separately |
| `check.py quick` on macOS, earlier version of the script | passed, about 5 minutes with one process |
| `check.py quick` on a new Linux | passed. A new Ubuntu 24.04 system folder without Lean, only the steps of the README. 816 s with one process while the machine was busy, `quick-linux.log`. A later version of the script passed there too, without network and with Mathlib already in place, 404 s |
| `check.py sample 2 --seed 40` on macOS, earlier version of the script | passed in 608 s with one process, both computed modules have the recorded bytes |
| `check.py sample 2 --seed 40` on Linux | passed in 195 s after `quick` (266 s), both computed modules have the recorded bytes, `kernel-linux.log`. Mathlib was already there (`--settings`) |
| `kernel.py` on Linux, on the result of this sample | `leanchecker` replays and accepts all 2,812 modules under the main theorem. `nanoda` accepts the main theorem, with exactly the 36,408 declarations of the export. The axioms of the export are the 2,649 of `axioms.txt`. 2,402 s with one process, up to 3.7 GB, `kernel-linux.log`. On macOS both gave the same with an earlier version of the script |
| `check.py full` on Linux, **a test of the flow only** | passed. In the folder of the sample it took the 2 computed modules and asked for the 2,639 others. A stand-in for Lean copied these from the second run, everything else was compiled |

## Controls that must fail

| Control | Result |
| --- | --- |
| One line of `groups.txt` less (two trials) | refused by Lean: the test that no case is missing is false |
| One group changed so that its search does not close | `full`: refused by Lean, the search returns false. `sample` and `kernel.py` stop before, because the sources are not those of the record |
| False theorem with side $4+2\sqrt3$, written into a module with the kernel switched off | refused by `leanchecker` and by `nanoda`, because it does not fit to its proof. The true theorem, written in the same way, is accepted by both |
| One permitted axiom less | refused by `nanoda`, which names the axiom |
| 55 tests of the scripts with a stand-in for Lean: files missing, doubled, changed or foreign, changed sources, wrong names and versions, another axiom, checkers that do nothing, a crash in place of a refusal | all as expected |

`leanchecker` gives all declarations to the kernel of Lean a second time. `nanoda` is another kernel, written in Rust by other authors. For both, the results of `native_decide` are axioms, so they do not repeat the computation. Only the full runs do.

When `nanoda` accepts a theorem, it prints `1 pretty printer errors: "Unable to print axioms"`. This is about printing the list of axioms, not about checking: the same line says that no declaration has a type error, and the exit code is 0. `kernel.py` reads the list from the export itself.
