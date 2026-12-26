import Rigidity
import CloseCentre

noncomputable section
namespace Gobel
open Sq29

def tol : ℝ := 1/40400
variable {v w u n : V}

theorem mass_precise (h : dot u u=1) : mass u ≤ 71/50 := by
  have w := sq_nonneg (|u.1|-|u.2|)
  rw [sub_sq,sq_abs,sq_abs] at w
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mass,add_sq,sq_abs,sq_abs]
  unfold dot at h
  linarith only [w,h]

theorem close_first (a : dot w w=1) (e : 1 ≤ dot w ex + 2*tol*mass w) :
    Close w ex := by
  have k := unit_box a
  rw [dot_comm,ex_dot,tol,mass] at e
  unfold dot at a
  have s : |w.2| ≤ 1/100 := by
    by_contra! b
    have t := mul_pos (sub_pos.mpr b) (show 0 < |w.2|+1/100-1/10100 by linarith only [b])
    have j := sq_abs w.2
    linarith only [k.1,t,a,j,e,sq_nonneg (w.1-1)]
  rw [Close,Box,ex]
  simp only [sub_zero]
  exact ⟨abs_le.mpr ⟨by linarith only [s,e,k.1],by linarith only [(abs_le.mp k.1).2]⟩,s⟩

theorem close_slant (a : dot w w=1) (e : 1 ≤ dot w diag + 2*tol*mass w) :
    Close w diag := by
  rw [dot_comm,tol] at e
  have p : 1-1/14000 ≤ dot diag w := by linarith only [e,mass_precise a]
  have b := dot_expand dsq w w
  rw [a] at b
  have g : |dot (J diag) w| ≤ 3/250 := by
    rw [abs_le]
    constructor <;> nlinarith only [b,p,sq_nonneg (dot diag w-1)]
  have x : |dot diag w-1|≤1/14000 := by
    rw [abs_le]
    constructor
    · linarith only [p]
    · linarith only [b,sq_nonneg (dot (J diag) w),sq_nonneg (dot diag w-1)]
  have aux (y : ℝ) (h : |y|≤3/250) :
      |dot diag w*(Real.sqrt 2/2)+y*(Real.sqrt 2/2) - Real.sqrt 2/2| ≤ 1/100 := by
    rw [show dot diag w*(Real.sqrt 2/2)+y*(Real.sqrt 2/2) - Real.sqrt 2/2 =
      ((dot diag w-1)+y)*(Real.sqrt 2/2) by ring,abs_mul,
      abs_of_pos (by positivity : 0<Real.sqrt 2/2)]
    have m := (abs_add_le (dot diag w-1) y).trans (add_le_add x h)
    apply (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ Real.sqrt 2/2)).trans
    linarith only [roots.2]
  have d := decomp dsq w
  obtain ⟨a1,a2⟩ := Prod.mk.inj (show
    ((dot diag w*(Real.sqrt 2/2)+ -(dot (J diag) w)*(Real.sqrt 2/2)),
    dot diag w*(Real.sqrt 2/2)+ dot (J diag) w*(Real.sqrt 2/2)) = (w.1,w.2) by
      simpa [diag,J] using d)
  exact ⟨by rw [← a1]; exact aux _ (by rw [abs_neg]; exact g),by rw [← a2]; exact aux _ g⟩

theorem close_angle (e : Box v u (2*tol)) (m : 1 ≤ dot w v) :
    1 ≤ dot w u + 2*tol*mass w := by
  have k : |dot w v-dot w u|≤2*tol*mass w := by
    rw [← dot_sub,dot]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have i := mul_le_mul_of_nonneg_left e.1 (abs_nonneg w.1)
    have j := mul_le_mul_of_nonneg_left e.2 (abs_nonneg w.2)
    simp only [Prod.fst_sub,Prod.snd_sub,mass]
    linarith only [i,j]
  linarith only [m,(abs_le.mp k).2]

theorem short_box (a : dot u u=1) (e : Box v u (2*tol)) :
    Rival29.Star.Short v := by
  have k := abs_le.mp (dot_error e (unit_box a))
  have s : |v.1-u.1|^2 ≤ (2*tol)^2 := by gcongr; exact e.1
  have t : |v.2-u.2|^2 ≤ (2*tol)^2 := by gcongr; exact e.2
  rw [sq_abs] at s t
  unfold Rival29.Star.Short dot
  unfold dot at a k
  unfold tol at s t k
  linarith only [s,t,a,k.2]

theorem find_axis {A B : Tile} (a : A.unit) (b : B.unit) (g : Apart A B)
    (h : dot u u=1) (e : Box (B.z-A.z) u (2*tol)) :
    ∃ v, Axis A.u v ∧ 1 ≤ dot v u + 2*tol*mass v := by
  have w : ∃ v, Axis A.u v ∧ 1 ≤ dot v (B.z-A.z) := by
    have k := Rival29.Star.necessary a b g (short_box h e)
    rw [Rival29.Star.Reaches,le_abs,le_abs] at k
    rcases k with (m|m)|(m|m)
    · exact ⟨_,Or.inl rfl,m⟩
    · exact ⟨-A.u,Or.inr (Or.inl rfl),by rw [neg_dot]; linarith only [m]⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),m⟩
    · exact ⟨-J A.u,Or.inr (Or.inr (Or.inr rfl)),by rw [neg_dot]; linarith only [m]⟩
  obtain ⟨v,k,r⟩ := w
  exact ⟨v,k,close_angle e r⟩

end Gobel
