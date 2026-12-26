#!/usr/bin/env python3
"""Checks the proof that 4+2*sqrt(2) is the least side of a square that holds 40 unit squares.

    python3 check.py quick              minutes: all of the proof except the large computation
    python3 check.py sample [N]         also computes N random parts of it (default 4) and takes the others from results/
    python3 check.py full               computes everything, about 260 processor hours

Options:
    --jobs J      processes for the large computation (default 2)
    --general J   processes for all modules that load Mathlib, up to 4.2 GB each (default 2, or 1 with --jobs 1)
    --work DIR    folder for the compiled files (default work/MODE). The same command goes on after a stop
    --seed S      for the sample. Without it every call draws a new sample

Next to every compiled file X.olean a note X.done says from what it was made and whether it was computed here or taken from
results/. A file is used again only if the note fits. `full` accepts only files that were computed here, by any mode. The notes are trusted:
to compute everything again, take a new folder with --work.

Before the first run, inside lean/:  lake exe cache get
Needs Python 3.9 and the Lean named in lean/lean-toolchain (elan installs it). Nothing else, no network.

Everything is judged by Lean. This program only starts it, compares hashes and reads the list of axioms.
"""
import argparse, hashlib, json, os, random, re, shutil, subprocess, sys, tarfile, time
from pathlib import Path

import generate

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("mode", choices=["quick", "sample", "full"])
ap.add_argument("n", nargs="?", type=int, default=4)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--general", type=int)
ap.add_argument("--work", type=Path)
ap.add_argument("--seed")
ap.add_argument("--settings", type=Path, help='use this Lean instead of lake: {"lean": program, "path": [folders of compiled Mathlib]}')
arg = ap.parse_args()
arg.general = min(arg.jobs, 2) if arg.general is None else arg.general
if min(arg.jobs, arg.general, arg.n) < 1:
    ap.error("the numbers must be at least 1")
src, root = here / "lean", (arg.work or here / "work" / arg.mode).resolve()
FLAGS = ["-j1", "-DwarningAsError=true", "-DmaxRecDepth=4096", "-DmaxHeartbeats=2000000", "-R", "."]
t0 = time.time()
say = lambda *a: print(f"[{time.time() - t0:6.0f} s]", *a, flush=True)
sha = lambda b: hashlib.sha256(b).hexdigest()


def stop(*a):
    say("FAILED:", *a)
    sys.exit(1)


# ---- Lean and Mathlib
if arg.settings:
    cfg = json.loads(arg.settings.read_text())
    lean, path = cfg["lean"], cfg["path"]
else:
    lake = lambda *a: subprocess.run(["lake", "env", *a], cwd=src, capture_output=True, text=True, check=True).stdout.strip()
    lean = str(Path(lake("lean", "--print-prefix")) / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    path = [p for p in lake(sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])").split(os.pathsep)
            if Path(p).is_dir() and Path(p).resolve() != (src / ".lake/build/lib/lean").resolve()]
r = subprocess.run([lean, "--version"], capture_output=True, text=True)
version = r.stdout.strip()
want = (src / "lean-toolchain").read_text().strip().split(":v")[1]
if r.returncode or not version.startswith(f"Lean (version {want}, "):
    stop("this needs Lean", want, "but found", version, r.stderr[:500])
if not any((Path(p) / "Mathlib" / "Tactic.olean").exists() for p in path):
    stop("compiled Mathlib not found, run `lake exe cache get` inside lean/")
env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": os.pathsep.join([str(root), *path])}
say(version)

# ---- sources
if root == src or src in root.parents:
    stop("the work folder must not be inside lean/")
root.mkdir(parents=True, exist_ok=True)
own = {}  # the modules of this proof, with their sources


def put(name, text):
    """Writes only what has changed."""
    p = root / name
    data = text if isinstance(text, bytes) else text.encode()
    if not p.exists() or p.read_bytes() != data:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)


def source(m, text):
    own[m] = text if isinstance(text, bytes) else text.encode()
    put(m.replace(".", "/") + ".lean", own[m])


general, modules = generate.general(here), generate.read_groups(here)
for m, text in general.items():
    if re.search(r"\b(sorry|admit|sorryAx)\b|^\s*axiom\s|debug\.skipKernelTC", text.decode(), re.M):
        stop("not allowed in a source:", m)
number = sum(len(m[2]) for m in modules.values())
names = sorted(modules)
runs, last = generate.runs(modules), generate.last(modules)
proof = {*general, *runs, *last}  # all that belongs to the theorem
others = {"Quick40", "Audit", "True40", "False40"}  # written by `quick`, by the test of the axioms and by kernel.py

# Lean looks into the work folder first. So no file of another version may lie there.
for p in sorted(root.rglob("*")):
    k = re.match(r"(.*?)\.(lean|olean|ilean)\b", p.relative_to(root).as_posix())
    if k and k[1].replace("/", ".") not in proof | others:
        stop(f"{p} does not belong to this version of the proof. Take a new folder with --work, or remove the file")
for m, text in general.items():
    source(m, text)


# ---- compiler
def where(m, end=".lean"):
    return root / (m.replace(".", "/") + end)


def imports(m):
    found = re.findall(r"^import (\S+)", own[m].decode(), re.M)
    if any(x not in own and x in proof | others for x in found):
        stop(m, "imports a module that has not been written yet")
    return [x for x in found if x in own]


def below(targets):
    """The modules and all of ours below them, in an order in which they can be compiled."""
    order, seen = [], set()

    def add(m):
        if m not in seen:
            seen.add(m)
            for x in imports(m):
                add(x)
            order.append(m)

    for m in targets:
        add(m)
    return order


SETUP = [version, FLAGS, sha((src / "lake-manifest.json").read_bytes())]
libs = {}  # beginning of a name -> library for these modules, and from what it was made
made = {}  # finished module -> hash of its compiled file
origin = {}  # finished module -> "computed" or "record"


def note(m):
    """Everything that the compiled file of m depends on."""
    return {"setup": SETUP, "library": [i for k, (_, i) in libs.items() if m.startswith(k)], "source": sha(own[m]), "imports": {x: made[x] for x in imports(m)}}


def finish(m, how):
    made[m], origin[m] = sha(where(m, ".olean").read_bytes()), how
    where(m, ".done").write_text(json.dumps({**note(m), "file": made[m], "origin": how}))


def finished(m):
    """Uses a compiled file again if its note fits to the sources, to all imports and to the file itself."""
    try:
        d = json.loads(where(m, ".done").read_text())
        h = sha(where(m, ".olean").read_bytes())
    except (OSError, ValueError):
        return False
    if not isinstance(d, dict) or d != {**note(m), "file": h, "origin": d.get("origin")} or d["origin"] != "computed":
        return False
    made[m], origin[m] = h, "computed"
    return True


def build(targets, jobs, quiet=True):
    """Compiles the modules and all of ours below them, except those that are finished."""
    todo, run = [], {}
    for m in below(targets):
        if m not in made and not (all(x in made for x in imports(m)) and finished(m)):
            todo.append(m)
    total, done = len(todo), 0
    if not quiet:
        say(f"{total} to compute now, {len(targets) - total} were computed here before")
    dep = {m: imports(m) for m in todo}
    try:
        while todo or run:
            for m, (p, t) in list(run.items()):
                if p.poll() is None:
                    continue
                del run[m]
                out, new = where(m, ".out").read_text(encoding="utf-8"), where(m, ".new")
                if p.returncode or not new.exists():
                    stop("Lean refuses", m, "\n" + out[:3000])
                where(m, ".done").unlink(missing_ok=True)
                new.replace(where(m, ".olean"))
                finish(m, "computed")
                done += 1
                if not quiet:
                    say(f"{m} accepted, {time.time() - t:.0f} s, {done} of {total}")
            for m in [m for m in todo if all(x in made for x in dep[m])][:max(0, jobs - len(run))]:
                todo.remove(m)
                if finished(m):  # an import was compiled again and gave the same file
                    total -= 1
                    continue
                where(m, ".new").unlink(missing_ok=True)
                lib = [f"--load-dynlib={p}" for k, (p, _) in libs.items() if m.startswith(k)]
                run[m] = subprocess.Popen([lean, *FLAGS, *lib, "-o", str(where(m, ".new").relative_to(root)), str(where(m).relative_to(root))],
                                          cwd=root, env=env, stdout=open(where(m, ".out"), "w"), stderr=subprocess.STDOUT), time.time()
            time.sleep(.1)
    finally:
        for p, _ in run.values():
            p.kill()


def native(main, prefix):
    """Compiles the checked functions of a module to a library, so that `native_decide` runs machine code made by Lean's compiler."""
    build([main], arg.general)
    out = root / ("lib" + main.lower() + {"darwin": ".dylib", "win32": ".dll"}.get(sys.platform, ".so"))
    order, known_as = below([main]), out.with_suffix(".done")
    made_of = sha(json.dumps([SETUP, {m: sha(own[m]) for m in order}]).encode())
    if not (out.exists() and known_as.exists() and known_as.read_text().split() == [made_of, sha(out.read_bytes())]):
        cc, objs = str(Path(lean).with_name("leanc" + Path(lean).suffix)), []
        for m in order:
            c, o = where(m, ".c"), where(m, ".o")
            subprocess.run([lean, *FLAGS, "-c", str(c), str(where(m).relative_to(root))], cwd=root, env=env, check=True)
            subprocess.run([cc, "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", "-c", str(c), "-o", str(o)], env=env, check=True, stderr=subprocess.DEVNULL)
            objs.append(str(o))
        subprocess.run([cc, "-shared", "-o", str(out), *objs], env=env, check=True, stderr=subprocess.DEVNULL)
        known_as.write_text(f"{made_of} {sha(out.read_bytes())}")
    libs[prefix] = str(out), made_of


# ---- reading the result
USUAL = {"propext", "Classical.choice", "Quot.sound"}
# the statement once more with nothing but Mathlib in it
FITS = """∃ (o : Fin 40 → ℝ × ℝ) (θ : Fin 40 → ℝ),
    let square := fun i => (fun x : ℝ × ℝ => ((o i).1 + x.1 * Real.cos (θ i) - x.2 * Real.sin (θ i), (o i).2 + x.1 * Real.sin (θ i) + x.2 * Real.cos (θ i))) ''
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
    (∀ i, square i ⊆ Set.Icc (0:ℝ) L ×ˢ Set.Icc (0:ℝ) L) ∧ ∀ i j, i ≠ j → Disjoint (interior (square i)) (interior (square j))"""


def axioms(module, names, extra=""):
    put("Audit.lean", f"import {module}\n{extra}\n" + "".join(f"#print axioms {n}\n" for n in names))
    r = subprocess.run([lean, *FLAGS, "Audit.lean"], cwd=root, env=env, capture_output=True, text=True, encoding="utf-8")
    if r.returncode:
        stop("Audit.lean", r.stdout[:3000])
    lists = re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]", r.stdout, re.S)
    if sorted(n for n, _ in lists) != sorted(names):
        stop("there must be one list of axioms for each of", names, "but there are lists for", [n for n, _ in lists])
    found = {n: {x.strip() for x in a.split(",")} for n, a in lists}
    return found


def compare(name, found, expected):
    if found != expected:
        stop(name, "unexpected axioms", sorted(found - expected)[:5], "missing", sorted(expected - found)[:5])


decided = lambda *n: {f"{x}._native.native_decide.ax_1_1" for x in n}
known = decided(*(f"Sq29.Forty.known{i}" for i in range(4)))

# ---- 1. the general part
say("general part: statement, packing, marks, correctness of the search")
build(["Statement40"], arg.general)
checked = ["Packing40.least_if_checked", "Packing40.fits_iff", "Packing40.fits_gobel", "Gobel.Wide.ten_bound", "Sq29.Global.assign", "Sq29.Forty.settled",
           "Sq29.Forty.boxed", "Sq29.Forty.avoid_sound"]
restated = f"example (L : ℝ) : Packing40.Fits L ↔ {FITS} := Iff.rfl"
for n, a in axioms("Statement40", checked, restated).items():
    if a - USUAL:
        stop(n, "uses", a - USUAL)
    say("proved with the usual axioms only:", n)
native("BoxSearch", "Known.")
native("Sets", "Full40")
libs["Quick40"] = libs["Full40"]
build(["Forty40"], arg.general)
say("the four classes of the known packing are settled")

# ---- 2. the last step
if arg.mode == "quick":
    # the same last step, with the results of the large computation as hypotheses
    parts = [names[i:i + 40] for i in range(0, len(names), 40)]
    lines = [f"def m{m[1:]} : Array Nat := #[{', '.join(modules[m][2])}]" for m in names]
    lines += [f"def q{i:03d} : List Batch := [" + ", ".join(f"({modules[m][0]}, {modules[m][1]}, m{m[1:]})" for m in p) + "]" for i, p in enumerate(parts)]
    both = " ++ (".join(f"q{i:03d}" for i in range(len(parts))) + ")" * (len(parts) - 1)
    source("Quick40", "import Forty40\nimport Statement40\nnamespace Sq29.Forty.Quick\n" + "\n".join(lines) + f"""
def groups : List Batch := {both}
theorem none_left : avoid known 5 45 (allImages groups) 0 = true := by native_decide
/-- If the listed groups close, `4+2√2` is the least side. -/
theorem least (h : ∀ b ∈ groups, b.ok = true) : IsLeast {{L : ℝ | Packing40.Fits L}} (4+2*Real.sqrt 2) :=
  Packing40.least_if_checked h known_ok none_left
end Sq29.Forty.Quick
""")
    say(f"the {number} listed groups must leave none of the 1,221,759 sets of five marks")
    build(["Quick40"], arg.general)
    a = axioms("Quick40", ["Sq29.Forty.Quick.least"])["Sq29.Forty.Quick.least"]
    compare("Quick.least", a, USUAL | known | decided("Sq29.Forty.Quick.none_left"))
    say(f"PASSED (quick). Proved: if the search closes for the {number} listed groups, 4+2*sqrt(2) is the least side.")
    say("Not computed here: that the search closes for them. See `sample` and `full`.")
    sys.exit(0)

(root / "settings.json").unlink(missing_ok=True)
differ = generate.not_recorded(here)
if differ and arg.mode == "sample":
    stop("the sources are not those of the record in results/, so its files can not be used. Different:", differ)
if differ:
    say("NOTE: the sources are not those of the record in results/. Different:", differ)
for m, text in runs.items():
    source(m, text)
native("Group", "Runs.")
lines = [l.split() for l in (here / "results" / "modules.sha256").read_text().splitlines()]
recorded = {n[:-6]: h for h, n in lines}
if len(lines) != len(recorded) or set(recorded) != set(names):
    stop("results/modules.sha256 must name every module of groups.txt once and nothing else")
if arg.mode == "sample":
    seed = arg.seed or str(random.SystemRandom().randrange(10**9))
    chosen = sorted(random.Random(seed).sample(names, min(arg.n, len(names))))
    for m in chosen:
        where(f"Runs.{m}", ".done").unlink(missing_ok=True)
else:
    seed, chosen = None, names
say(f"large computation: {len(chosen)} of {len(names)} modules" + (f", seed {seed}" if seed else ""))
build([f"Runs.{m}" for m in chosen], arg.jobs, quiet=False)
differ = [m for m in chosen if made[f"Runs.{m}"] != recorded[m]]
say(f"Lean accepts {len(chosen)} of {len(chosen)}. Byte for byte the recorded files: {len(chosen) - len(differ)} of {len(chosen)}", differ[:10] or "")
if arg.mode == "sample":
    if differ:
        stop("Lean accepts a computed module, but it is not the recorded file. So the record can not stand for the others")
    archive = {}
    with tarfile.open(here / "results" / "modules.tar.xz") as tar:
        for x in tar:
            if x.isdir():
                continue
            m = Path(x.name).name[:-6]
            if not x.isfile() or not x.name.endswith(".olean") or m not in recorded or m in archive:
                stop("results/modules.tar.xz: not expected, or there twice:", x.name)
            archive[m] = tar.extractfile(x).read()
            if sha(archive[m]) != recorded[m]:
                stop("results/modules.tar.xz does not fit to modules.sha256:", m)
    if len(archive) != len(names):
        stop("results/modules.tar.xz: missing", sorted(set(names) - set(archive))[:10])
    for m in names:
        if m not in chosen and not finished(f"Runs.{m}"):
            put(f"Runs/{m}.olean", archive[m])
            finish(f"Runs.{m}", "record")
    del archive

for m, text in last.items():
    source(m, text)
build(["Main40"], arg.general)
main = ["Packing40.squares_in_squares_40", "Packing40.fits_iff_le"]
restated = f"example : IsLeast {{L : ℝ | {FITS}}} (4+2*Real.sqrt 2) := Packing40.squares_in_squares_40"
expected = USUAL | known | decided("Sq29.Forty.none_left", *(f"Sq29.Forty.run{m[1:]}" for m in names))
found = axioms("Main40", main, restated)
for n in main:
    compare(n, found[n], expected)
order = below(["Main40"])
if set(order) != proof or any(sha(where(m, ".olean").read_bytes()) != made[m] for m in order):
    stop("the modules below the theorem are not exactly those of this proof, or a file has changed")
here_computed = sum(origin[f"Runs.{m}"] == "computed" for m in names)
if arg.mode == "full" and set(origin[m] for m in order) != {"computed"}:
    stop("a file was not computed here")
put("axioms.txt", "\n".join(sorted(found[main[0]])) + "\n")
put("settings.json", json.dumps({"mode": arg.mode, "lean": lean, "path": path}, indent=1))
say(f"{main[0]}: {len(expected)} axioms, exactly the 3 usual ones, {len(names)} modules, 4 known classes and the test of the sets")
if arg.mode == "full":
    say(f"PASSED (full). Lean accepts all {len(order)} modules, and all were computed in this work folder.")
    say(f"Of the {len(names)} files of the large computation {len(names) - len(differ)} are byte for byte the recorded ones."
        + (" The others were accepted by Lean too, so the proof does not depend on this." if differ else ""))
else:
    say(f"PASSED (sample). {len(chosen)} modules were computed now" + (f", {here_computed - len(chosen)} earlier in this folder" if here_computed > len(chosen) else "")
        + f". {len(names) - here_computed} are taken from the record and were not computed again.")
