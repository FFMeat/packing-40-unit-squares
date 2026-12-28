import Count40

/-! Support of an arbitrary outer tile. The inscribed coordinate square of
half-width r is strictly inside as soon as r times the axis mass is below 1/2. -/
noncomputable section
namespace Gobel.Equality
open Sq29
variable {F : Board} {k : Fin 40} {A : Tile} {z w v : V} {r : ℝ}

theorem safe_half (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (a : Outer (F k).z) : 1 + mass (F k).u/2 ≤ yy (F k).z := by
  obtain ⟨l,h,b,_⟩ := a
  have q := (p.1 k).1
  have g := mass_precise q
  let m := mass (F k).u/2
  have M : m ≤ 71/100 := by unfold m; linarith only [g]
  have n : 1/2 ≤ m := by unfold m; linarith only [(mass_bound q).1]
  by_contra! bad
  let t := yy (F k).z-m
  have e : 0 ≤ t := by unfold t; linarith only [M,b]
  have u : t < 1 := by unfold t m; linarith only [bad]
  let z := (F k).tip (-ey) t
  have i : (F k).inner z := (F k).tip_inner _ e u
  have x := inner_support q i (n:=ex) (by simp [ex])
  rw [ex_dot,ex_dot,(width_xy _).1] at x
  have d : |xy z - xy (F k).z| < m := by simpa [xy] using x
  have y : yy z = yy (F k).z-t*m := by
    have e₁ := (F k).tip_dot (-ey) t
    rw [neg_dot,ey_dot,neg_dot,ey_dot,width_neg,(width_xy _).2] at e₁
    unfold yy z m
    linarith only [e₁]
  apply wall_avoid s p f _ _ _ _ i
  · linarith only [(abs_lt.mp d).1,l,M]
  · linarith only [(abs_lt.mp d).2,h,M]
  · nlinarith only [b,M,n,y,u]
  · have w : yy (F k).z = t + m := by unfold t; ring
    nlinarith only [y,w,u,M]

theorem safe_both (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (a : Outer (F k).z) : 1 + mass (F k).u/2 ≤ xy (F k).z ∧
      1 + mass (F k).u/2 ≤ yy (F k).z := by
  refine ⟨?_,safe_half s p f a⟩
  have w : Outer (flip F k).z := ⟨a.2.2.1,a.2.2.2,a.1,a.2.1⟩
  have t := safe_half s (flip_pack p) f.flip w
  simpa only [flip,Function.comp_apply,swT,yy_sw,mass,abs_neg] using t

theorem mass_proj (a : |w.1| ≤ r) (b : |w.2| ≤ r) (v : V) : |dot v w| ≤ mass v*r := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mass,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _))
    (mul_le_mul_of_nonneg_left b (abs_nonneg _))

theorem core (a : A.unit) (x : |xy z - xy A.z| ≤ r) (y : |yy z - yy A.z| ≤ r)
    (m : mass A.u * r < 1/2) : A.inner z := by
  have u : |(z-A.z).1| ≤ r := by simpa [xy] using x
  have v : |(z-A.z).2| ≤ r := by simpa [yy] using y
  apply (inner_proj a _).mpr
  exact ⟨(mass_proj u v _).trans_lt m,(mass_proj u v _).trans_lt
    (by simpa only [mass,J,abs_neg,add_comm] using m)⟩

theorem strict_budget {m t : ℝ} (a : 1 ≤ m) (b : t < 1-m/2) : m*t < 1/2 := by
  nlinarith only [mul_lt_mul_of_pos_left b (show 0 < m by linarith),sq_nonneg (m-1)]

theorem inner_sliver (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (a : Outer (F k).z) (l : 19/10 ≤ r) (u : r < 2) :
    (F k).inner (loc r r) := by
  obtain ⟨x,y⟩ := safe_both s p f a
  let t := r-1-mass (F k).u/2
  have m := mass_precise (p.1 k).1
  apply core (r:=t) (p.1 k).1
  · rw [xy_loc,abs_le]; unfold t
    constructor <;> linarith only [x,l,a.2.1,m]
  · rw [yy_loc,abs_le]; unfold t
    constructor <;> linarith only [y,l,a.2.2.2,m]
  exact strict_budget (mass_bound (p.1 k).1).1 (by unfold t; linarith only [u])

theorem seam_exact (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (a : Outer (F k).z)
    (clear : ∀ z, xy z + yy z = 4 → |xy z-yy z| ≤ 1 → ¬(F k).inner z) :
    xy (F k).z = 3/2 ∧ yy (F k).z = 3/2 := by
  obtain ⟨x,y⟩ := safe_both s p f a
  let t := (4-xy (F k).z-yy (F k).z)/2
  let z := loc (xy (F k).z+t) (yy (F k).z+t)
  have c : 0 ≤ t := by unfold t; linarith only [a.2.1,a.2.2.2]
  have w : 1/2 ≤ mass (F k).u * t := by
    by_contra! e
    apply clear z
    · rw [xy_loc,yy_loc]; unfold t; ring
    · rw [xy_loc,yy_loc,abs_le]
      constructor <;> linarith only [a.1,a.2.1,a.2.2.1,a.2.2.2]
    apply core (p.1 k).1 _ _ e
    · rw [xy_loc,add_sub_cancel_left,abs_of_nonneg c]
    · rw [yy_loc,add_sub_cancel_left,abs_of_nonneg c]
  have b : t ≤ 1-mass (F k).u/2 := by unfold t; linarith only [x,y]
  have d := (mass_bound (p.1 k).1).1
  have m : mass (F k).u = 1 := by
    by_contra ne
    nlinarith only [w,sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
      mul_le_mul_of_nonneg_left b (show 0 ≤ mass (F k).u by linarith only [d])]
  rw [m] at w
  unfold t at w
  constructor <;> linarith only [w,a.1,a.2.2.1]

end Gobel.Equality
#print axioms Gobel.Equality.inner_sliver
#print axioms Gobel.Equality.seam_exact
