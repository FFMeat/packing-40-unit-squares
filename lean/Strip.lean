import Symmetry

noncomputable section
namespace Gobel
open Sq29

variable {A B C Vt : Tile} {p : V}

def mass (u : V) := |u.1|+|u.2|
def bar : ℝ := 1-answer/2
def joint : V := loc 2 2

theorem width_xy (u : V) : width u ex = mass u/2 ∧ width u ey = mass u/2 := by
  simp [ex,ey,width,dot,J,mass,add_comm]

theorem mass_bound {u : V} (a : dot u u=1) : 1 ≤ mass u ∧ mass u ≤ 2 := by
  have w := unit_box a
  have f := mul_nonneg (abs_nonneg u.1) (abs_nonneg u.2)
  have k : 1 ≤ mass u ^ 2 := by
    rw [mass,add_sq,sq_abs,sq_abs]
    unfold dot at a
    linarith only [a,f]
  constructor
  · have m : 0 ≤ mass u := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith only [k,m]
  · unfold mass
    linarith only [w.1,w.2]

theorem inside_floor (a : A.fits answer) (u : A.u=ex) :
    1/2-answer/2 ≤ A.z.2 := by
  have r := (fits_iff.mp a).2
  rw [(width_xy A.u).2,u] at r
  simp [ex,mass] at r
  linarith only [r,neg_le_abs A.z.2]

theorem at_seg (v : A.unit) (u : A.u=ex) (l : 1/2-answer/2 ≤ A.z.2)
    (m : A.z.2≤3/2-answer/2) (y : p.2 = bar)
    (x : |p.1-A.z.1| ≤ 1/2) : A.closed p := by
  apply (closed_proj v _).mpr
  rw [u,ex_dot]
  refine ⟨x,?_⟩
  simp [dot,J,ex,y,bar,abs_le]
  constructor <;> linarith only [l,m]

theorem continuous_wall (h : Arm answer A B C) (k : ArmLock answer A B C)
    (u : A.z.2 ≤ 3/2-answer/2) (v : B.z.2 ≤ 3/2-answer/2)
    (w : A.fits answer) (z : B.fits answer)
    (x : -answer/2 ≤ p.1) (t : p.1 ≤ 3-answer/2) (y : p.2=bar) :
    A.closed p ∨ B.closed p ∨ C.closed p := by
  rcases le_total p.1 (1-answer/2) with i|i
  · left
    apply at_seg h.a.valid k.au (inside_floor w k.au) u y
    rw [k.ax,abs_le]
    constructor <;> linarith only [x,i]
  right
  rcases le_total p.1 (2-answer/2) with j|j
  · left
    apply at_seg h.b.valid k.bu (inside_floor z k.bu) v y
    rw [k.bx,abs_le]
    constructor <;> linarith only [i,j]
  right
  apply at_seg h.c.valid k.cu (inside_floor h.floor k.cu) _ y
  · rw [k.cz,abs_le]; dsimp; constructor <;> linarith only [j,t]
  · rw [k.cz]; dsimp; linarith

theorem cant_pass (h : Arm answer A B C) (k : ArmLock answer A B C)
    (a : Near A (loc (1/2) (1/2)) ex) (b : Near B (loc (3/2) (1/2)) ex)
    (z : B.fits answer)
    (c : Near Vt (loc (3/2) (3/2)) ex) (f : Apart Vt A) (g : Apart Vt B)
    (j : Apart Vt C) : bar + mass Vt.u/2 ≤ Vt.z.2 := by
  have d := mass_bound c.valid
  obtain ⟨m,n⟩ := c.pos
  have r := a.pos.2
  have s := b.pos.2
  simp only [loc,abs_le] at m n r s
  by_contra! bad
  have l : 0 < mass Vt.u/2 := by linarith only [d.1]
  let t := (Vt.z.2-bar)/(mass Vt.u/2)
  have t0 : 0 ≤ t := div_nonneg (by unfold bar; linarith only [n.1]) l.le
  have t1 : t < 1 := (div_lt_iff₀ l).mpr (by linarith only [bad])
  let q := Vt.tip (-ey) t
  have iq : Vt.inner q := Vt.tip_inner _ t0 t1
  have y : q.2 = bar := by
    have p := Vt.tip_dot (-ey) t
    rw [width_neg,(width_xy Vt.u).2,neg_dot,neg_dot,ey_dot,ey_dot] at p
    have x : t*(mass Vt.u/2)=Vt.z.2-bar := div_mul_cancel₀ _ l.ne'
    unfold q
    linarith only [p,x]
  have w := inner_support c.valid iq (show ex ≠ 0 by simp [ex])
  rw [ex_dot,ex_dot,(width_xy Vt.u).1,abs_lt] at w
  rcases continuous_wall h k (by linarith only [r.2]) (by linarith only [s.2]) h.start z
      (by linarith only [w.1,m.1,d.2]) (by linarith only [w.2,m.2,d.2]) y with o|o|o
  · exact Rival29.outside c.valid a.valid f o iq
  · exact Rival29.outside c.valid b.valid g o iq
  · exact Rival29.outside c.valid h.c.valid j o iq

end Gobel
