import Sq29.Plane
import Sq29.GridOps

/-! Real meaning of the integer placement certificate. All center, marker
and rounded reference coordinates here are scaled by 4,000,000. The integers
in a plane are unscaled normal coordinates and a scaled threshold. -/
namespace Sq29.Discrete

noncomputable def vec (p : Z2) : V := (p.1,p.2)

def Box.Has (b : Box) (z : V) : Prop :=
  b.lo.1 ≤ z.1 ∧ z.1 ≤ b.hi.1 ∧ b.lo.2 ≤ z.2 ∧ z.2 ≤ b.hi.2

def Plane.Holds (p : Plane) (z : V) : Prop := (p.t:ℝ) ≤ dot (vec p.d) z
def Hits (r : Rule) (z : V) : Prop := ∃ p ∈ r, p.Holds z

structure Pose where
  bin : ℕ
  z : V

def Static (g : Grid) (marks : Marks) (active : Active) (i : Label) (p : Pose) : Prop :=
  p.bin < g.K ∧ (g.initial (marks i) p.bin).Has p.z ∧
  (∀ k : ℕ, k < 4 → Hits (g.own (marks i) p.bin k) p.z) ∧
  ∀ j : Label, i ≠ j →
    (active j = true → Hits (g.ban (marks j) p.bin) p.z) ∧
    (active j = false → ∀ k : ℕ, k < 4 →
      g.useNearest (marks i) (marks j) p.bin k = true →
      Hits (g.nearest (marks i) (marks j) p.bin k) p.z)

def Pair (g : Grid) (x y : Pose) : Prop :=
  ∃ j : ℕ, j < 4*g.K ∧
    (g.incident x.bin j = true ∨ g.incident y.bin j = true) ∧
    ((g.width x.bin j + g.width y.bin j : ℤ):ℝ) ≤ dot (vec (g.ray j).d) (x.z-y.z)

def Realized (g : Grid) (marks : Marks) (active : Active) (p : Label → Pose) : Prop :=
  (∀ i, active i = true → Static g marks active i (p i)) ∧
  (∀ i j, active i = true → active j = true → i ≠ j → Pair g (p i) (p j))

def InBoxes (reference : Marks) (active : Active) (p : Label → Pose) (r : ℤ) : Prop :=
  ∀ i, active i = true → (around (reference i) r).Has (p i).z

/-- Root implication. Only the canonical reference labels allow capture. -/
def Classified (g : Grid) (marks reference : Marks) (active : Active)
    (capture : Bool) : Prop :=
  ∀ p, Realized g marks active p → capture = true ∧ InBoxes reference active p 1749996

/-- The second pass starts with all orientations again. -/
def Refined (g : Grid) (marks reference : Marks) (active upright : Active) : Prop :=
  ∀ p, Realized g marks active p → InBoxes reference active p 1750004 →
    InBoxes reference active p 7996 ∧
    ∀ i, active i = true → g.angleOK (upright i) (p i).bin = true

end Sq29.Discrete
