import WideRail

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

structure Gain (x y : ℝ) : Prop where
  xmin : -(1/40) ≤ x
  xmax : x ≤ 11/100
  ymin : -(1/100) ≤ y
  ymax : y ≤ 11/100
  step : ∀ a b : ℝ, 1/4 ≤ a → a ≤ 1 → 1/4 ≤ b → b ≤ 1 → 0 < a*x+b*y

theorem increment (m : c*c+s*s=1) (a : 99/100≤c) (q : |s|≤11/100) :
    1-c ≤ 6/100*|s| := by
  have b : c≤1 := by linarith only [m,sq_nonneg s,sq_nonneg (c-1)]
  have v := mul_le_mul_of_nonneg_right q (abs_nonneg s)
  rw [abs_mul_abs_self] at v
  linarith only [m,v,abs_nonneg s,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr b)]

theorem margin (m : c*c+s*s=1) (e : 99/100≤c) (q : |s|≤11/100)
    (r : c-1≤y) (g : c+s-1≤y) (j : x≤11/100) (u : y ≤ 11/100)
    (l : 0<c*x+s*(y+(1-1/2))) (w : 0<c*x+s*(y+(1-9/10))) : Gain x y := by
  have p : 0<c := by linarith only [e]
  have h : -(1/100) ≤ y := by linarith only [r,e]
  have v := increment m e q
  rcases le_total 0 s with f|f
  · rw [abs_of_nonneg f] at v q
    have i : -(22/100)*s < x := by
      apply lt_of_mul_lt_mul_left _ p.le
      linarith only [w,mul_le_mul_of_nonneg_left u f,mul_le_mul_of_nonneg_right e f,f]
    have k : 94/100*s ≤ y := by linarith only [g,v]
    refine ⟨by linarith only [i,q],j,h,u,?_⟩
    intro a b al au bl _
    linarith only [f,mul_lt_mul_of_pos_left i (show 0<a by linarith only [al]),
      mul_le_mul_of_nonneg_left k (show 0≤b by linarith only [bl]),
      mul_le_mul_of_nonneg_right au f,mul_le_mul_of_nonneg_right bl f]
  · rw [abs_of_nonpos f] at v
    have b : c≤1 := by linarith only [m,sq_nonneg s,sq_nonneg (c-1)]
    have i : -(49/100)*s < x := by
      apply lt_of_mul_lt_mul_left _ p.le
      linarith only [l,mul_le_mul_of_nonpos_left h f,mul_le_mul_of_nonpos_right b f]
    have k : 6/100*s ≤ y := by linarith only [r,v]
    refine ⟨by linarith only [i,f],j,h,u,?_⟩
    intro a b al _ bl bu
    linarith only [f,mul_lt_mul_of_pos_left i (show 0<a by linarith only [al]),
      mul_le_mul_of_nonneg_left k (show 0≤b by linarith only [bl]),
      mul_le_mul_of_nonpos_right al f,mul_le_mul_of_nonpos_right bu f]

theorem slope_cost (h : End L A B C) (p : L<answer) :
    Gain ((toe C).1-(elbow answer).1) ((toe C).2-(elbow answer).2) := by
  have i := h.c.valid
  refine margin i h.c.ahead h.c.narrow ?_ ?_ ?_ ?_
    (project_toe h p le_rfl (by norm_num)) (project_toe h p (by norm_num) le_rfl)
  · have j := (abs_le.mp (h.c.fit (C.point (1/2) (-(1/2)))
      ⟨1/2,-(1/2),by norm_num,by norm_num,rfl⟩).2).1
    simp [elbow,toe,Tile.point,J] at j ⊢
    linarith only [j,p]
  · have j := (abs_le.mp (h.c.fit (C.point (-(1/2)) (-(1/2)))
      ⟨-(1/2),-(1/2),by norm_num,by norm_num,rfl⟩).2).1
    simp [elbow,toe,Tile.point,J] at j ⊢
    linarith only [j,p]
  all_goals
    obtain ⟨m,n⟩ := h.c.pos
    simp only [loc,abs_le] at m n
    simp [elbow,toe,Tile.point,J]
    linarith only [m.2,n.2,(abs_le.mp (unit_box i).1).2,
      (abs_le.mp h.c.narrow).1,(abs_le.mp h.c.narrow).2]

end Wide

end Gobel
