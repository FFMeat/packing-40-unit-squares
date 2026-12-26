import RivalFaces
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Gobel
open Sq29

/- A transverse line through opposite faces. All lengths are true chord
lengths. The distinguished parameter t serves only to order disjoint chords. -/
structure Line where
  o : V
  d : V
  unit : dot d d = 1

variable {l : Line} {A B : Tile} {x y t : ℝ}

def Line.atX (l : Line) (x : ℝ) := l.o + x • l.d
def proj (l : Line) (A : Tile) := dot A.u l.d
def coord (l : Line) (A : Tile) (x : ℝ) := dot A.u (l.atX x - A.z)
def west (l : Line) (A : Tile) := (-1/2 - coord l A 0) / proj l A
def east (l : Line) (A : Tile) := (1/2 - coord l A 0) / proj l A

structure Cross (l : Line) (A : Tile) (t : ℝ) : Prop where
  valid : A.unit
  forward : 0 < proj l A
  window : |dot (J l.d) (l.o - A.z)| + |dot (J l.d) A.u|/2 < proj l A/2
  through : |coord l A t| < 1/2

theorem eval (l : Line) (A : Tile) (x : ℝ) :
    coord l A x = coord l A 0 + x * proj l A := by
  simp [coord,Line.atX,proj]; ring

theorem face_in (h : 0 < proj l A) : coord l A (west l A) = -1/2 := by
  rw [eval,west,div_mul_cancel₀ _ h.ne']
  ring

theorem face_out (h : 0 < proj l A) : coord l A (east l A) = 1/2 := by
  rw [eval,east,div_mul_cancel₀ _ h.ne']
  ring

theorem incr (h : 0 < proj l A) : StrictMono (coord l A) := by
  intro x y g
  rw [eval l A x,eval l A y]
  exact add_lt_add_right (mul_lt_mul_of_pos_right g h) _

theorem Cross.ticks (h : Cross l A t) : west l A < t ∧ t < east l A := by
  have r := abs_lt.mp h.through
  constructor
  · apply (incr h.forward).lt_iff_lt.mp
    rw [face_in h.forward]
    linarith only [r.1]
  · apply (incr h.forward).lt_iff_lt.mp
    rw [face_out h.forward]
    exact r.2

theorem Cross.inner (h : Cross l A t) (f : west l A < x) (g : x < east l A) :
    A.inner (l.atX x) := by
  have m := incr h.forward
  have b : |coord l A x| < 1/2 := by
    have j := m f
    have k := m g
    rw [face_in h.forward] at j
    rw [face_out h.forward] at k
    exact abs_lt.mpr ⟨by linarith only [j],k⟩
  refine (inner_proj h.valid _).mpr ⟨b, ?_⟩
  let y := dot (J A.u) (l.atX x - A.z)
  have a : proj l A * y = dot (J l.d) (l.o - A.z) - dot (J l.d) A.u * coord l A x := by
    have e := dot_expand h.valid (J l.d) (l.atX x - A.z)
    rw [dot_JJ, dot_comm A.u (J l.d)] at e
    have w : dot (J l.d) (l.atX x - A.z) = dot (J l.d) (l.o - A.z) := by
      simp [Line.atX]
    rw [w] at e
    unfold proj coord y
    linarith only [e]
  apply lt_of_mul_lt_mul_left _ h.forward.le
  change proj l A * |y| < _
  rw [← abs_of_pos h.forward, ← abs_mul, abs_of_pos h.forward, a]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  linarith only [h.window,mul_le_mul_of_nonneg_left b.le (abs_nonneg (dot (J l.d) A.u))]

theorem Cross.ordered (a : Cross l A x) (b : Cross l B y) (apart : Apart A B)
    (h : x < y) : east l A ≤ west l B := by
  by_contra! bad
  obtain ⟨p,hp,kp⟩ := exists_between
    (show max (west l A) (west l B) < min (east l A) (east l B) from
      max_lt (lt_min (a.ticks.1.trans a.ticks.2) ((a.ticks.1.trans h).trans b.ticks.2))
        (lt_min bad (b.ticks.1.trans b.ticks.2)))
  exact apart _ (a.inner (lt_of_le_of_lt (le_max_left _ _) hp)
    (lt_of_lt_of_le kp (min_le_left _ _)))
    (b.inner (lt_of_le_of_lt (le_max_right _ _) hp) (lt_of_lt_of_le kp (min_le_right _ _)))

theorem Cross.cost (a : Cross l A x) : west l A + 1 ≤ east l A := by
  have h : proj l A ≤ 1 := by
    have c := a.valid
    have d := l.unit
    unfold Tile.unit dot at c
    unfold dot at d
    unfold proj dot
    linarith only [sq_nonneg (A.u.1-l.d.1),sq_nonneg (A.u.2-l.d.2),c,d]
  apply (incr a.forward).le_iff_le.mp
  rw [face_out a.forward,eval]
  have r := face_in a.forward
  rw [eval] at r
  linarith only [h,r]

theorem Cross.fixed (a : Cross l A x) (h : east l A ≤ west l A+1) :
    A.u = l.d ∧ dot l.d (A.z-l.o) = west l A+1/2 := by
  have k := face_in a.forward
  have j := face_out a.forward
  rw [le_antisymm h a.cost,eval] at j
  rw [eval] at k
  have t : proj l A = 1 := by linarith only [k,j]
  have u : A.u = l.d := by
    have c := a.valid
    have d := l.unit
    unfold Tile.unit dot at c
    unfold dot at d
    unfold proj dot at t
    ext <;> nlinarith only [c,d,t,sq_nonneg (A.u.1-l.d.1),sq_nonneg (A.u.2-l.d.2)]
  refine ⟨u,?_⟩
  rw [t] at k
  simp [coord,Line.atX,u] at k
  rw [dot_sub]
  linarith only [k]

end Gobel
