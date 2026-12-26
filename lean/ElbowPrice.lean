import Probe

noncomputable section
namespace Gobel
open Sq29

/- Tilt of an end tile under a board wall. x, y measure the material corner
relative to (3,1). The cross-section is 1/4 below that nominal corner. -/
variable {x y c s a b : ℝ}

structure Front (x y c s : ℝ) : Prop where
  norm : c*c+s*s = 1
  ahead : 9/10 < c
  narrow : |s| < 1/10
  mid : |y| < 1/10
  wallA : c - 1 ≤ y
  wallB : c + s - 1 ≤ y
  reach : 0 ≤ c*x+s*(y+1/4)

structure Inclined (a b : ℝ) : Prop where
  xlo : 3/5 < a
  xhi : a < 4/5
  ylo : 3/5 < b
  yhi : b < 4/5

theorem sine_loss (h : Front x y c s) : 1-c ≤ |s|/10 ∧ c ≤ 1 := by
  have g : c ≤ 1 := by nlinarith only [h.norm,sq_nonneg s,h.ahead]
  have v : s*s ≤ |s|/10 := by
    have t := mul_le_mul_of_nonneg_right h.narrow.le (abs_nonneg s)
    rw [abs_mul_abs_self] at t
    linarith only [t]
  refine ⟨?_,g⟩
  linarith only [mul_nonneg (sub_nonneg.mpr g) (show 0≤c by linarith only [h.ahead]),h.norm,v]

theorem front_idle (h : Front x y c s) (n : Inclined a b) (z : s=0) :
    0 ≤ a*x + b*y ∧ (a*x + b*y ≤ 0 → x=0 ∧ y=0 ∧ c=1 ∧ s=0) := by
  have u : c = 1 := by nlinarith only [z,h.norm,h.ahead]
  have px : 0≤x := by have k := h.reach; rw [z,u] at k; linarith only [k]
  have py : 0≤y := by linarith only [h.wallA,u]
  have m := mul_nonneg (show 0≤a-3/5 by linarith only [n.xlo]) px
  have r := mul_nonneg (show 0≤b-3/5 by linarith only [n.ylo]) py
  constructor
  · linarith only [m,r,px,py]
  intro k
  exact ⟨by linarith only [m,r,px,py,k],by linarith only [m,r,px,py,k],u,z⟩

theorem front_plus (h : Front x y c s) (n : Inclined a b) (p : 0<s) : 0 < a*x+b*y := by
  have v := (sine_loss h).1
  rw [abs_of_pos p] at v
  have r : 9/10*s ≤ y := by linarith only [h.wallB,v]
  have m := (abs_lt.mp h.mid).2
  have j : -(2/5)*s ≤ x := by
    apply le_of_mul_le_mul_left _ (show 0<c by linarith only [h.ahead])
    linarith only [h.reach,mul_lt_mul_of_pos_left m p, mul_lt_mul_of_pos_right h.ahead p,p]
  have k := mul_le_mul_of_nonneg_left j (show 0≤a by linarith only [n.xlo])
  have l := mul_le_mul_of_nonneg_left r (show 0≤b by linarith only [n.ylo])
  linarith only [k,l,mul_lt_mul_of_pos_right n.xhi p,mul_lt_mul_of_pos_right n.ylo p,p]

theorem front_minus (h : Front x y c s) (n : Inclined a b) (p : s<0) : 0 < a*x+b*y := by
  have v := (sine_loss h).1
  rw [abs_of_neg p] at v
  have r : s/10 ≤ y := by linarith only [h.wallA,v]
  have m := (abs_lt.mp h.mid).1
  have j : -(3/20)*s ≤ x := by
    apply le_of_mul_le_mul_left _ (show 0<c by linarith only [h.ahead])
    linarith only [h.reach,mul_lt_mul_of_neg_left m p,mul_le_mul_of_nonpos_right (sine_loss h).2 p.le]
  have k := mul_le_mul_of_nonneg_left j (show 0≤a by linarith only [n.xlo])
  have l := mul_le_mul_of_nonneg_left r (show 0≤b by linarith only [n.ylo])
  linarith only [k,l,mul_lt_mul_of_neg_right n.xlo p,mul_lt_mul_of_neg_right n.yhi p,p]

theorem weighted_front (h : Front x y c s) (n : Inclined a b) :
    0 ≤ a*x+b*y ∧ (a*x+b*y ≤ 0 → x=0 ∧ y=0 ∧ c=1 ∧ s=0) := by
  rcases lt_trichotomy s 0 with j|j|j
  · have k := front_minus h n j
    exact ⟨k.le, fun q => False.elim (not_lt.mpr q k)⟩
  · exact front_idle h n j
  · have k := front_plus h n j
    exact ⟨k.le, fun q => False.elim (not_lt.mpr q k)⟩

end Gobel
