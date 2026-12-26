import WideDisk

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

theorem rr : 1414/1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415/1000 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  constructor <;> nlinarith only [h,Real.sqrt_nonneg 2]

theorem short_box (h : Axis diag u) (e : Box v u (1/10)) : Short v := by
  have f : |u.1| ≤ 708/1000 ∧ |u.2| ≤ 708/1000 := by
    rcases h with rfl|rfl|rfl|rfl <;> simp [diag,J,abs_le] <;>
      constructor <;> linarith only [rr.1,rr.2]
  have w {i j : ℝ} (a : |i-j| ≤ 1/10) (b : |j| ≤ 708/1000) :
      i*i ≤ (808/1000)^2 := by
    rw [← sq,← sq_abs]
    have v := abs_sub_abs_le_abs_sub i j
    gcongr
    linarith only [v,a,b]
  unfold Short dot
  linarith only [w e.1 f.1,w e.2 f.2]

theorem close_angle (e : Box v u ((1/10))) (m : 99/100 ≤ dot w v) :
    99/100 ≤ dot w u + (1/10)*mass w := by
  have k : |dot w v-dot w u|≤(1/10)*mass w := by
    rw [← dot_sub,dot]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have i := mul_le_mul_of_nonneg_left e.1 (abs_nonneg w.1)
    have j := mul_le_mul_of_nonneg_left e.2 (abs_nonneg w.2)
    simp only [Prod.fst_sub,Prod.snd_sub,mass]
    linarith only [i,j]
  linarith only [m,(abs_le.mp k).2]

theorem find_axis {A B : Tile} (a : A.unit) (b : B.unit) (g : Apart A B)
    (h : Axis diag u) (e : Box (B.z-A.z) u ((1/10))) :
    ∃ v, Axis A.u v ∧ 99/100 ≤ dot v u + (1/10)*mass v := by
  have w : ∃ v, Axis A.u v ∧ 99/100 ≤ dot v (B.z-A.z) := by
    have k := necessary a b g (short_box h e)
    rw [Reaches,le_abs,le_abs] at k
    rcases k with (m|m)|(m|m)
    · exact ⟨_,Or.inl rfl,m⟩
    · exact ⟨-A.u,Or.inr (Or.inl rfl),by rw [neg_dot]; linarith only [m]⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),m⟩
    · exact ⟨-J A.u,Or.inr (Or.inr (Or.inr rfl)),by rw [neg_dot]; linarith only [m]⟩
  obtain ⟨v,k,r⟩ := w
  exact ⟨v,k,close_angle e r⟩

theorem align_axes (h : Axis u w) (k : Axis n v)
    (g : 99/100 ≤ dot w v + (1/10)*mass w) : ∃ z, Axis u z ∧ 99/100 ≤ dot z n + (1/10)*mass z := by
  rcases k with rfl|rfl|rfl|rfl
  · exact ⟨w,h,g⟩
  · refine ⟨-w,axis_sign h,?_⟩
    simpa [mass] using g
  · refine ⟨-J w,axis_sign (axis_quarter h),?_⟩
    rw [neg_dot,dot_J,neg_neg]
    simpa [mass,J,add_comm] using g
  · refine ⟨J w,axis_quarter h,?_⟩
    rw [dot_neg] at g
    rw [dot_J]
    simpa [mass,J,add_comm] using g

end Wide

end Gobel
