#!/usr/bin/env python3
"""Two more checks of the compiled proof. python3 kernel.py WORK [leanchecker] [nanoda]     (both if none is named)

WORK is the folder of a finished `check.py sample` or `check.py full`. Both programs come with the Lean toolchain.
leanchecker: gives every declaration of every module under `Main40` to the kernel of Lean once more.
nanoda: a second kernel, written in Rust by other authors, reads the export of the main theorem with everything below it.
Both must accept the proof. Then they get two more theorems that were written with the kernel switched off, in the same way:
a true one (side 4+2√2), which they must accept, and a false one (side 4+2√3), which they must refuse because it does not fit
to its proof. A crash is not a refusal. nanoda must also refuse the main theorem if one of the permitted axioms is taken away, and name this axiom.
What `native_decide` computed is an axiom for both programs, so they do not repeat the computation.
"""
import hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

import generate

here, t0 = Path(__file__).resolve().parent, time.time()
MAIN, TOOLS = "Packing40.squares_in_squares_40", ["leanchecker", "nanoda"]
say = lambda *a: print(f"[{time.time() - t0:6.0f} s]", *a, flush=True)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def stop(*a):
    say("FAILED:", *a)
    sys.exit(1)


what = sys.argv[2:] or TOOLS
if len(sys.argv) < 2 or sys.argv[1].startswith("-") or set(what) - set(TOOLS):
    print(__doc__)
    sys.exit(f"unknown: {sorted(set(what) - set(TOOLS))}" if set(what) - set(TOOLS) else "the work folder is missing")
root = Path(sys.argv[1]).resolve()
if not (root / "settings.json").exists():
    stop("no finished `check.py sample` or `check.py full` in", root)
cfg = json.loads((root / "settings.json").read_text(encoding="utf-8"))
tools = Path(cfg["lean"]).parent
env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": os.pathsep.join([str(root), *cfg["path"]]), "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}"}


def run(*a):
    r = subprocess.run([*map(str, a)], cwd=root, env=env, text=True, encoding="utf-8", errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode, " ".join(r.stdout.split())


# ---- the modules that must be there: the files in lean/, those that check.py writes, nothing else
source = {**generate.general(here), **generate.runs(generate.read_groups(here)), **generate.last(generate.read_groups(here))}
source = {m: x if isinstance(x, bytes) else x.encode() for m, x in source.items()}
expected = set(source)
where = lambda m, end: root / (m.replace(".", "/") + end)
mods = []


def add(m):
    if m in mods:
        return
    if not where(m, ".lean").exists():
        stop("missing", where(m, ".lean"))
    for x in re.findall(r"^import (\S+)", where(m, ".lean").read_text(encoding="utf-8"), re.M):
        if x in expected or where(x, ".lean").exists() or where(x, ".olean").exists():
            add(x)
    mods.append(m)


add("Main40")
if set(mods) != expected:
    stop("under Main40 there must be", len(expected), "modules. Missing", sorted(expected - set(mods))[:5], "not expected", sorted(set(mods) - expected)[:5])
record = 0
for m in mods:
    try:
        d = json.loads(where(m, ".done").read_text())
        fits = where(m, ".lean").read_bytes() == source[m] and d["source"] == sha(where(m, ".lean")) and d["file"] == sha(where(m, ".olean"))
        record += d["origin"] != "computed"
    except (OSError, ValueError, KeyError, TypeError):
        fits = False
    if not fits:
        stop(m, "is not made from the present sources, has changed since check.py was run, or was not finished")
if record and generate.not_recorded(here):
    stop("modules were taken from results/, but the sources are not those of the record. Different:", generate.not_recorded(here))
say(f"{len(mods)} modules under Main40, exactly those of this proof, made from the present sources, unchanged since `check.py {cfg['mode']}`")

# ---- a true and a false theorem, both written past the kernel in the same way
for name, side in ("True40", "2"), ("False40", "3"):
    where(name, ".olean").unlink(missing_ok=True)
    where(name, ".lean").write_text(f"""import Main40
set_option debug.skipKernelTC true in
theorem Packing40.{name} : IsLeast {{L : ℝ | Fits L}} (4+2*Real.sqrt {side}) := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``squares_in_squares_40)
""", encoding="utf-8")
    code, text = run(cfg["lean"], "-o", f"{name}.olean", f"{name}.lean")
    if code or not where(name, ".olean").exists():
        stop(f"the test module {name} was not compiled:", text[:1000])

if "leanchecker" in what:
    def replay(m):
        """With -v leanchecker names the module that it gives to the kernel."""
        code, text = run(tools / "leanchecker", "-v", m)
        if not re.search(rf"(^| )replaying {re.escape(m)}( |$)", text):
            stop("leanchecker does not say that it replayed", m, code, text[:1000])
        return code, text

    for m in mods:
        code, text = replay(m)
        if code or text != f"replaying {m}":
            stop("leanchecker refuses", m, code, text[:1000])
    say(f"leanchecker replayed and accepts {len(mods)} of {len(expected)} modules")
    code, text = replay("True40")
    if code or text != "replaying True40":
        stop("leanchecker refuses the true test theorem:", code, text[:1000])
    code, text = replay("False40")
    if code != 1 or "declaration type mismatch, 'Packing40.False40' has type" not in text:
        stop("leanchecker does not refuse the false theorem for the right reason:", code, text[:1000])
    say("leanchecker accepts the true test theorem and refuses the false one:", text[-330:])

if "nanoda" in what:
    permitted = (here / "results" / "axioms.txt").read_text().split()

    def export(module, name):
        """Writes the export, compares its axioms with results/axioms.txt and returns the number of declarations."""
        with open(root / "proof.export", "w") as f:
            r = subprocess.run([str(tools / "leanexport"), module, "--", name], cwd=root, env=env, stdout=f, stderr=subprocess.PIPE, text=True)
        if r.returncode:
            stop("leanexport", name, r.stderr[:1000])
        names, ax, number = {0: ""}, [], 0
        for l in open(root / "proof.export", encoding="utf-8"):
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
            stop(name, "axioms not in results/axioms.txt", sorted(set(ax) - set(permitted))[:5], "missing", sorted(set(permitted) - set(ax))[:5])
        say(f"export of {name}: {(root / 'proof.export').stat().st_size} bytes, {number} declarations, its {len(ax)} axioms are exactly those of results/axioms.txt")
        return number

    def second(axioms):
        (root / "nanoda.json").write_text(json.dumps(dict(
            export_file_path=str(root / "proof.export"), use_stdin=False, permitted_axioms=axioms, unpermitted_axiom_hard_error=True,
            nat_extension=True, string_extension=True, num_threads=1, print_success_message=True)))
        return run(tools / "nanoda_bin", root / "nanoda.json")

    def accepts(name, number):
        code, text = second(permitted)
        n = re.search(r"Checked (\d+) declarations with no typechecker errors", text)
        if code or not n or int(n[1]) != number or number <= len(permitted):
            stop("nanoda does not accept", name, f"with all its {number} declarations:", code, text[-1000:])
        say(f"nanoda accepts {name}: {text[:300]}")

    accepts(MAIN, export("Main40", MAIN))
    away = permitted[-1] if permitted[-1] != "propext" else permitted[-2]
    code, text = second([x for x in permitted if x != away])
    if code != 1 or f'unpermitted axiom "{away}"' not in text:
        stop("nanoda does not refuse the missing axiom for the right reason:", code, text[-1000:])
    say("nanoda refuses the main theorem without one permitted axiom:", text[:200])
    accepts("the true test theorem", export("True40", "Packing40.True40"))
    export("False40", "Packing40.False40")
    code, text = second(permitted)
    if code != 101 or "assertion failed: self.def_eq(" not in text:
        stop("nanoda does not refuse the false theorem for the right reason:", code, text[-1000:])
    say("nanoda refuses the false theorem, the types are not equal:", text[:200])
    (root / "proof.export").unlink()
say("PASSED:", " and ".join(dict.fromkeys(what)), "" if set(what) == set(TOOLS) else "(the other program was not run)")
