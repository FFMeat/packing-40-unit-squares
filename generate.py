"""The sources that are written from lean/groups/groups.txt, and the comparison with the sources of the record.

Used by check.py, which compiles them, and by kernel.py, which compares the compiled proof with them.
"""
import hashlib, re


def read_groups(here):
    """Module -> (grid, limit of nodes, groups)."""
    rows = [l.split() for l in (here / "lean/groups/groups.txt").read_text().splitlines() if not l.startswith("#")]
    modules = {r[0]: (r[1], r[2], r[3:]) for r in rows}
    if len(modules) != len(rows) or not all(re.fullmatch(r"B\d{4}", r[0]) and len(r) > 3 and all(re.fullmatch("[0-9]+", x) for x in r[1:]) for r in rows):
        raise SystemExit("FAILED: groups.txt has a module twice, or a line that is not a list of numbers")
    return modules


def general(here):
    """The sources in lean/."""
    return {".".join(f.relative_to(here / "lean").with_suffix("").parts): f.read_bytes() for f in sorted((here / "lean").rglob("*.lean")) if ".lake" not in f.parts}


def runs(modules):
    """The large computation, one theorem for each module."""
    return {f"Runs.{m}": f"import Group\n\nnamespace Sq29.Forty\ndef masks{m[1:]} : Array Nat := #[{', '.join(masks)}]\n"
            f"theorem run{m[1:]} : closes {grid} {limit} masks{m[1:]} = true := by native_decide\nend Sq29.Forty\n"
            for m, (grid, limit, masks) in modules.items()}


def last(modules):
    """The last step: the results in parts of 40, then all together."""
    names = sorted(modules)
    parts, out = [names[i:i + 40] for i in range(0, len(names), 40)], {}
    for i, p in enumerate(parts):
        proof = "List.forall_mem_nil _"
        for m in reversed(p):
            proof = f"List.forall_mem_cons.2 ⟨run{m[1:]},\n  {proof}⟩"
        out[f"Parts.P{i:03d}"] = "import Finish\n" + "".join(f"import Runs.{m}\n" for m in p) + f"""
namespace Sq29.Forty
def part{i:03d} : List Batch := [{', '.join(f'({modules[m][0]}, {modules[m][1]}, masks{m[1:]})' for m in p)}]
theorem part{i:03d}_ok : ∀ b ∈ part{i:03d}, b.ok = true := {proof}
end Sq29.Forty
"""
    proof = "List.forall_mem_nil _"
    for i in reversed(range(len(parts))):
        proof = f"List.forall_mem_append.2 ⟨part{i:03d}_ok,\n  {proof}⟩"
    out["Full40"] = "import Forty40\n" + "".join(f"import Parts.P{i:03d}\n" for i in range(len(parts))) + f"""
namespace Sq29.Forty
def batches : List Batch := {' ++ ('.join(f'part{i:03d}' for i in range(len(parts)))} ++ []{')' * (len(parts) - 1)}

theorem batches_ok : ∀ b ∈ batches, b.ok = true := {proof}

/-- Every set of five unused marks avoids one of the groups or an image of it, or it is known. -/
theorem none_left : avoid known 5 45 (allImages batches) 0 = true := by native_decide

/-- **`4+2√2` is the least side of a square that holds 40 unit squares.** -/
theorem forty : IsLeast {{L : ℝ | ∃ T : Fin 40 → Sq29.Tile, Packing L T}} (4+2*Real.sqrt 2) :=
  forty_of_groups batches_ok none_left

end Sq29.Forty
"""
    return out


def not_recorded(here):
    """What differs from results/sources.sha256, the sources from which the recorded modules were made."""
    own, need = general(here), []

    def add(m):
        if m in own and m not in need:
            need.append(m)
            for x in re.findall(r"^import (\S+)", own[m].decode(), re.M):
                add(x)

    add("Group")
    want = {m.replace(".", "/") + ".lean" for m in need} | {"groups/groups.txt", "lean-toolchain"}
    lines = [l.split() for l in (here / "results/sources.sha256").read_text().splitlines()]
    listed = {n: h for h, n in lines}
    if len(lines) != len(want) or set(listed) != want:
        return sorted(set(listed) ^ want) or ["a name twice in results/sources.sha256"]
    return [n for n in sorted(want) if hashlib.sha256((here / "lean" / n).read_bytes()).hexdigest() != listed[n]]
