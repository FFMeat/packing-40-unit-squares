import WideAxis

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

structure Tilt (u : V) : Prop where
  xlo : 1/4 ≤ u.1
  xhi : u.1 ≤ 1
  ylo : 1/4 ≤ u.2
  yhi : u.2 ≤ 1
  front : 865/1000 ≤ dot u diag
  turn : |dot (J diag) u| ≤ 502/1000

theorem toward (p : dot u u = 1) (h : 99/100 ≤ dot u diag + 1/10*mass u) :
    122/100 ≤ u.1+u.2 ∧ 865/1000 ≤ dot u diag := by
  have j := mass_precise p
  have r : dot u diag = (u.1+u.2)*Real.sqrt 2/2 := by simp [dot,diag];ring
  have y : 0 ≤ u.1+u.2 := by
    by_contra! f
    linarith only [h,j,r,mul_nonpos_of_nonpos_of_nonneg f.le (Real.sqrt_nonneg 2)]
  have k := mul_le_mul_of_nonneg_left rr.2.le y
  have a : 1 ≤ u.1+u.2 := by linarith only [h,j,k,r]
  have c := unit_box p
  rw [mass,abs_of_nonneg (show 0≤u.1 by linarith only [a,(abs_le.mp c.2).2]),
    abs_of_nonneg (show 0≤u.2 by linarith only [a,(abs_le.mp c.1).2])] at h
  constructor <;> linarith only [h,k,r,
    mul_le_mul_of_nonneg_left rr.1.le y]

theorem tilt (p : dot u u=1) (h : 99/100 ≤ dot u diag + 1/10*mass u) : Tilt u := by
  obtain ⟨f,g⟩ := toward p h
  have j := unit_box p
  have l := dot_expand dsq u u
  rw [p] at l
  refine ⟨?_,(abs_le.mp j.1).2,?_,(abs_le.mp j.2).2,g,?_⟩
  · unfold dot at p
    linarith only [p,f,sq_nonneg (u.1-1/4),sq_nonneg (u.2-97/100)]
  · unfold dot at p
    linarith only [p,f,sq_nonneg (u.2-1/4),sq_nonneg (u.1-97/100)]
  · rw [dot_comm u diag] at g
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [l,g,sq_nonneg (dot diag u-865/1000)]

theorem near_slope {m : V} (a : A.unit) (b : B.unit) (g : Apart A B)
    (j : Box A.z z (1/20)) (k : Box B.z m (1/20)) (r : Axis diag (m-z)) :
    ∃ v, Axis A.u v ∧ Tilt v := by
  have t : Box (B.z-A.z) (m-z) (1/10) := by
    obtain ⟨f,i⟩ := j
    obtain ⟨l,o⟩ := k
    simp only [Box,Prod.fst_sub,Prod.snd_sub,abs_le] at f i l o ⊢
    constructor <;> constructor <;> linarith only [f.1,f.2,i.1,i.2,l.1,l.2,o.1,o.2]
  obtain ⟨u,e,s⟩ := find_axis a b g r t
  obtain ⟨v,d,p⟩ := align_axes e r s
  exact ⟨v,d,tilt (d.norm a) p⟩

end Wide

end Gobel
