#!/usr/bin/env python3
"""Checks the proof that the packing of 40 unit squares in the least square is the only one.

    python3 uniqueness/check.py WORK             compiles the 16 files in uniqueness/lean/ and compares the axioms
    python3 uniqueness/check.py WORK kernels     then also gives the result to leanchecker and nanoda, as ../kernel.py does

WORK is the folder of a finished `check.py sample` or `check.py full`. It is only read. New files go to a temporary folder.
The proof uses the large computation of the first theorem and computes nothing new.

With `kernels` both programs must accept the proof. Then they get two theorems that were written with the kernel switched off:
a true one (two packings of side 4+2√2 agree), which they must accept, and a false one (two packings of side 4+2√3 agree, but there
one can shift all squares), which they must refuse because it does not fit to its proof. nanoda must also refuse the theorem if one of
the permitted axioms is taken away, and name this axiom.

Lean judges the proof. This program starts it, compares hashes and reads the lists of axioms.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

top, t0 = Path(__file__).resolve().parents[1], time.time()
sys.path.insert(0, str(top))
import generate

MODULES = ("End40 Line40 Frames40 Metric40 Edges40 Zones40 Count40 Core40 West40 Four40 Inside40 Touch40 Recover40 Expose40 "
           "Complete40 Consumer40").split()
MAIN = "CheckForty.minimum_and_uniqueness"
# these use the large computation, all other theorems must do without it
FINAL = {MAIN, "Packing40.unique", "Packing40.eq_gobel", *(f"Gobel.Equality.{x}" for x in ("windows", "rigidity", "least_from_supply"))}
USUAL = {"propext", "Classical.choice", "Quot.sound"}
say = lambda *a: print(f"[{time.time() - t0:6.0f} s]", *a, flush=True)
sha = lambda b: hashlib.sha256(b).hexdigest()


def stop(*a):
    say("FAILED:", *a)
    sys.exit(1)


if len(sys.argv) not in (2, 3) or sys.argv[1].startswith("-") or sys.argv[2:] not in ([], ["kernels"]):
    sys.exit(__doc__)
base = Path(sys.argv[1]).resolve()
if not (base / "settings.json").exists():
    stop("no finished `check.py sample` or `check.py full` in", base)
cfg = json.loads((base / "settings.json").read_text(encoding="utf-8"))
tools = Path(cfg["lean"]).parent

# ---- the first theorem: exactly the modules of this version, unchanged since check.py was run
groups, record = generate.read_groups(top), 0
source = {**generate.general(top), **generate.runs(groups), **generate.last(groups)}
for m, text in source.items():
    text, p = text if isinstance(text, bytes) else text.encode(), base / m.replace(".", "/")
    try:
        d = json.loads(p.with_suffix(".done").read_text())
        fits = p.with_suffix(".lean").read_bytes() == text and d["source"] == sha(text) and d["file"] == sha(p.with_suffix(".olean").read_bytes())
        record += d["origin"] != "computed"
    except (OSError, ValueError, KeyError, TypeError):
        fits = False
    if not fits:
        stop(m, "is not made from the present sources, has changed since check.py was run, or was not finished")
if record and generate.not_recorded(top):
    stop("modules were taken from results/, but the sources are not those of the record")
permitted = (top / "results" / "axioms.txt").read_text().split()
say(f"the {len(source)} modules of the first theorem are there and unchanged. {record} of them were taken from the record")

files = {p.stem: p.read_bytes() for p in (top / "uniqueness" / "lean").glob("*.lean")}
if set(files) != set(MODULES) or set(files) & set(source):
    stop("uniqueness/lean must hold exactly the files", MODULES)
for m, text in files.items():
    if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|\+native|^\s*axiom\s|skipKernelTC", text.decode(), re.M):
        stop("not allowed in a source:", m)

work = Path(tempfile.mkdtemp(prefix="uniqueness-"))
env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": os.pathsep.join([str(work), str(base), *cfg["path"]]), "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}"}


def run(*a):
    r = subprocess.run([*map(str, a)], cwd=work, env=env, text=True, encoding="utf-8", errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode, " ".join(r.stdout.split())


def write(m, text):
    """Compiles one module and returns what Lean prints."""
    (work / f"{m}.lean").write_bytes(text)
    code, out = run(cfg["lean"], "-j1", "-DwarningAsError=true", "-o", f"{m}.olean", f"{m}.lean")
    if code or not (work / f"{m}.olean").exists():
        stop("Lean refuses", m, out[:3000])
    return out


def check():
    seen = set()
    for m in MODULES:
        out, names = write(m, files[m]), re.findall(r"^#print axioms (\S+)", files[m].decode(), re.M)
        found = {n: set(a.split(", ")) for n, a in re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]", out)}
        if not names or sorted(found) != sorted(names):
            stop("there must be one list of axioms for each of", names, "but there are lists for", sorted(found))
        for n, a in found.items():
            if a != set(permitted) if n in FINAL else not a <= USUAL:
                stop(n, "unexpected axioms", sorted(a - set(permitted if n in FINAL else USUAL))[:5])
        seen |= set(found)
        say(f"{m} accepted:", ", ".join(f"{n} ({len(found[n])} axioms)" for n in names))
    if not FINAL <= seen:
        stop("no list of axioms for", sorted(FINAL - seen))
    say(f"PASSED. Lean accepts the {len(MODULES)} files. {MAIN} has exactly the {len(permitted)} axioms of results/axioms.txt.")


def kernels():
    for name, side in ("TrueUnique", 2), ("FalseUnique", 3):
        write(name, f"""import Consumer40
namespace CheckForty
set_option debug.skipKernelTC true in
theorem {name} : IsLeast {{L : ℝ | ∃ o t, legal L (pieces o t)}} (4+2*Real.sqrt 2) ∧
    ∀ o t a b, legal (4+2*Real.sqrt {side}) (pieces o t) → legal (4+2*Real.sqrt {side}) (pieces a b) →
      ∃ σ : Fin 40 ≃ Fin 40, ∀ i, pieces o t i = pieces a b (σ i) := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``minimum_and_uniqueness)
end CheckForty
""".encode())
    for m in [*MODULES, "TrueUnique"]:
        code, text = run(tools / "leanchecker", "-v", m)
        if code or text != f"replaying {m}":
            stop("leanchecker does not replay and accept", m, code, text[:1000])
    code, text = run(tools / "leanchecker", "-v", "FalseUnique")
    if code != 1 or "declaration type mismatch, 'CheckForty.FalseUnique' has type" not in text:
        stop("leanchecker does not refuse the false theorem for the right reason:", code, text[:1000])
    say(f"leanchecker replays and accepts the {len(MODULES)} files and the true test theorem, and refuses the false one:", text[:200])

    def export(module, name):
        """Writes the export, compares its axioms with results/axioms.txt and returns the number of declarations."""
        with open(work / "proof.export", "w") as f:
            r = subprocess.run([str(tools / "leanexport"), module, "--", name], cwd=work, env=env, stdout=f, stderr=subprocess.PIPE, text=True)
        if r.returncode:
            stop("leanexport", name, r.stderr[:1000])
        names, ax, number = {0: ""}, [], 0
        for l in open(work / "proof.export", encoding="utf-8"):
            if l.startswith('{"in":'):
                d = json.loads(l)
                k = "str" if "str" in d else "num"
                p, s = names[d[k]["pre"]], str(d[k]["str"] if k == "str" else d[k]["i"])
                names[d["in"]] = f"{p}.{s}" if p else s
            elif l.startswith('{"inductive"'):
                d = json.loads(l)["inductive"]
                number += len(d["types"]) + len(d["ctors"]) + len(d["recs"])
            elif l.startswith(('{"axiom"', '{"def"', '{"thm"', '{"opaque"', '{"quot"')):
                number += 1
                if l.startswith('{"axiom"'):
                    ax.append(names[json.loads(l)["axiom"]["name"]])
        if sorted(ax) != sorted(permitted):
            stop(name, "the axioms of the export are not those of results/axioms.txt")
        return number

    def second(axioms):
        (work / "nanoda.json").write_text(json.dumps(dict(
            export_file_path=str(work / "proof.export"), use_stdin=False, permitted_axioms=axioms, unpermitted_axiom_hard_error=True,
            nat_extension=True, string_extension=True, num_threads=1, print_success_message=True)))
        return run(tools / "nanoda_bin", work / "nanoda.json")

    def accepts(module, name):
        number, (code, text) = export(module, name), second(permitted)
        n = re.search(r"Checked (\d+) declarations with no typechecker errors", text)
        if code or not n or int(n[1]) != number or number <= len(permitted):
            stop("nanoda does not accept", name, f"with all its {number} declarations:", code, text[-1000:])
        say(f"nanoda accepts {name} with all {number} declarations below it, its axioms are those of results/axioms.txt")

    accepts("Consumer40", MAIN)
    away = [x for x in permitted if x not in USUAL][-1]
    code, text = second([x for x in permitted if x != away])
    if code != 1 or f'unpermitted axiom "{away}"' not in text:
        stop("nanoda does not refuse the missing axiom for the right reason:", code, text[-1000:])
    say("nanoda refuses the theorem without one permitted axiom:", text[:200])
    accepts("TrueUnique", "CheckForty.TrueUnique")
    export("FalseUnique", "CheckForty.FalseUnique")
    code, text = second(permitted)
    if code != 101 or "assertion failed: self.def_eq(" not in text:
        stop("nanoda does not refuse the false theorem for the right reason:", code, text[-1000:])
    say("nanoda refuses the false theorem, the types are not equal:", text[:200])
    say("PASSED: leanchecker and nanoda")


try:
    check()
    if sys.argv[2:]:
        kernels()
finally:
    shutil.rmtree(work)
