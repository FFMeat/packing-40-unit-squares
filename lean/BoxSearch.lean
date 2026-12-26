import Group

/-! The search with a second kind of leaf: each of the ten boxes of `Gobel.Wide.ten_bound` contains the whole
region of the centre of some tile. Computation only. The order of the splits has no influence on correctness. -/
namespace Sq29.Forty
open Discrete

/-- the ten centres, rounded, one unit is 4000000 -/
def ten : List Z2 := [
  (-11656854,-11656854),(-7656854,-11656854),(-3656854,-11656854),
  (0,-8485281),(2828427,-5656854),(5656854,-2828427),(8485281,0),
  (11656854,3656854),(11656854,7656854),(11656854,11656854)]

/-- 1/20 without the rounding of the centres -/
def near : Int := 199996

def holds (s : Board) (active : Active) (q : Z2) : Bool :=
  (ids active).any fun i => (readAt s i).tile.all fun z => z.shape.all fun v => inBox (around q near) v.z

def captured (s : Board) (active : Active) : Bool := ten.all (holds s active)

def hull (t : Sq29.Discrete.Tile) : Box :=
  t.foldl (fun b z => z.shape.foldl (fun b p =>
    let v := p.z
    ⟨(min b.lo.1 v.1,min b.lo.2 v.2),(max b.hi.1 v.1,max b.hi.2 v.2)⟩) b)
    ⟨(high.toInt,high.toInt),(-high.toInt,-high.toInt)⟩

def far : Int := 1600000

/-- a cut at the edge of one of the ten boxes, a little inside -/
def aim (s : Board) (active : Active) : Option Split :=
  let inside : Int := 20000
  let hs := (ids active).map fun i => (i,hull (readAt s i).tile)
  let one (q : Z2) : Int × Option Split := hs.foldl (fun best e =>
    let b := e.2
    if b.hi.1 < q.1-near || q.1+near < b.lo.1 || b.hi.2 < q.2-near || q.2+near < b.lo.2 then best else
    let cs : List (Int × Plane) := [
      (q.1-near-b.lo.1,⟨(1,0),q.1-near+inside⟩),(b.hi.1-q.1-near,⟨(1,0),q.1+near-inside⟩),
      (q.2-near-b.lo.2,⟨(0,1),q.2-near+inside⟩),(b.hi.2-q.2-near,⟨(0,1),q.2+near-inside⟩)]
    let g := cs.foldl (fun g f => if g.1 < f.1 then f else g) (-far,⟨(1,0),0⟩)
    if g.1 < best.1 then (g.1,some ⟨e.1,g.2,1,1⟩) else best) (far,none)
  let w := ten.foldl (fun w q => let m := one q; if w.1 < m.1 then m else w) (0,none)
  if w.1 < far then w.2 else none

def boxSearch (t : Table) (active : Active) (plan : Schedule) (js : List Label) (s : Board) (budget : Nat) :
    Nat → Option Nat
  | 0 => none
  | depth + 1 =>
    if budget == 0 then none
    else if js.any (fun i => active i && (readAt s i).tile.isEmpty) then some (budget-1)
    else
      match propagate t active js s plan.rounds with
      | none => some (budget-1)
      | some u =>
        if captured u active then some (budget-1)
        else
          let z := (aim u active).getD (suggest plan.method u js)
          if z.weight == 0 || !active z.i then none
          else
            match boxSearch t active plan js (child u z.i z.h) (budget-1) depth with
            | none => none
            | some left => boxSearch t active plan js (child u z.i (reversePlane z.h)) left depth

def boxLeft (t : Table) (limit m : Nat) : Option Nat :=
  boxSearch t (enabled m) (plan limit) (ids (enabled m)) (initialBoard t (enabled m)) limit 80

/-- For every set of the list each leaf is empty or has the ten boxes. -/
def boxes (k limit : Nat) (ms : Array Nat) : Bool :=
  let c := source (grid k)
  inputOK c &&
    let t := table c
    ms.all fun m => (boxLeft t limit m).isSome

end Sq29.Forty
