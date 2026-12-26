import Rigidity

noncomputable section
namespace Gobel
open Sq29

/- Feasibility of the explicit forty-square configuration is independent
of neighbourhood uniqueness. The same coordinates are used for both. -/
variable {i j m n r : I} {k l : K}
theorem h_range (i : I) : -(3/2) ≤ h i ∧ h i ≤ 3/2 := by
  fin_cases i <;> norm_num [h]

theorem step_box (k : K) :
    let z := step k
    1/2-answer/2 ≤ z.1 ∧ z.1 ≤ -(1/2) ∧
    1/2-answer/2 ≤ z.2 ∧ z.2 ≤ -(1/2) ∧ z.1+z.2 ≤ 3-answer := by
  fin_cases k <;> norm_num [step,loc,answer] <;>
    (repeat' apply And.intro) <;> linarith only [roots.1]

theorem upright_fit (k : K) : (ref (corner 0 k)).fits answer := by
  obtain ⟨a,b,c,d,_⟩ := step_box k
  apply fits_of_axes
  · change |(step k).1|+width ex ex≤answer/2
    rw [abs_of_nonpos (by linarith only [b]),(width_xy ex).1]
    norm_num [mass,ex]
    linarith only [a]
  · change |(step k).2|+width ex ey≤answer/2
    rw [abs_of_nonpos (by linarith only [d]),(width_xy ex).2]
    norm_num [mass,ex]
    linarith only [c]

theorem flat_height (k : K) : dot diag (step k) + width ex diag ≤ -2 := by
  have t := (step_box k).2.2.2.2
  have p := Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)
  have w := mul_le_mul_of_nonneg_left t p.le
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold answer at w
  simp [dot,diag,width,ex,J,abs_of_pos (show 0 < Real.sqrt 2/2 by positivity)]
  linarith only [w,s]

theorem headroom (x y : ℝ) (a : -(3/2) ≤ x ∧ x ≤ 3/2)
    (b : -(3/2) ≤ y ∧ y ≤ 3/2) :
    |(pt x y).1|+1≤answer/2 ∧ |(pt x y).2|+1≤answer/2 := by
  have p := Real.sqrt_nonneg 2
  have l := mul_le_mul_of_nonneg_right a.1 p
  have r := mul_le_mul_of_nonneg_right a.2 p
  have c := mul_le_mul_of_nonneg_right b.1 p
  have d := mul_le_mul_of_nonneg_right b.2 p
  simp only [pt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,diag,J,smul_eq_mul,answer]
  constructor <;> rw [← le_sub_iff_add_le,abs_le] <;> constructor <;> linarith only [l,r,c,d,roots.2]

theorem centre_fit (i j : I) : (ref (mid i j)).fits answer := by
  have w := (mass_bound dsq).2
  have m := headroom _ _ (h_range i) (h_range j)
  apply fits_of_axes
  · change |(pt (h i) (h j)).1|+width diag ex≤_
    rw [(width_xy diag).1]
    linarith only [w,m.1]
  · change |(pt (h i) (h j)).2|+width diag ey≤_
    rw [(width_xy diag).2]
    linarith only [w,m.2]

theorem grid_gap (d : i ≠ j) : 1 ≤ |h i-h j| := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (d rfl) | norm_num [h]

theorem grid_apart (a : mid i j ≠ mid m n) : Apart (ref (mid i j)) (ref (mid m n)) := by
  have t : diag≠0 := by intro g; have v := dsq; rw [g,zero_dot] at v; norm_num at v
  by_cases d : i=m
  · have q : j≠n := fun e => a (by rw [d,e])
    apply apart_of_axis (scene _) (scene _) (show J diag≠0 by
      intro h
      have z := congrArg J h
      simp [t] at z)
    change width diag (J diag) + width diag (J diag) ≤
      |dot (J diag) (pt (h i) (h j)-pt (h m) (h n))|
    rw [dot_sub,across_pt,across_pt,width_J]
    have w : width diag diag=1/2 := by simp [width,dsq]
    rw [w]
    linarith only [grid_gap q]
  · apply apart_of_axis (scene _) (scene _) t
    change width diag diag + width diag diag ≤
      |dot diag (pt (h i) (h j)-pt (h m) (h n))|
    rw [dot_sub,along,along]
    have w : width diag diag=1/2 := by simp [width,dsq]
    rw [w]
    linarith only [grid_gap d]

end Gobel
