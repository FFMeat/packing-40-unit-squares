import WideTilt

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

def site (t : ℝ) := pt (t-2) (-(3/2))

theorem axis_deviation {d : V} (h : Box v w (1/20)) (e : dot d d=1) :
    |dot d v-dot d w| ≤ 71/1000 := by
  rw [← dot_sub,dot]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have a := mul_le_mul_of_nonneg_left h.1 (abs_nonneg d.1)
  have b := mul_le_mul_of_nonneg_left h.2 (abs_nonneg d.2)
  have c := mass_precise e
  unfold mass at c
  simp only [Prod.fst_sub,Prod.snd_sub]
  linarith only [a,b,c]

theorem route_tick (m : Box T.z (site t) (1/20)) (p : T.unit) :
    |coord (ray answer) T t| < 1/2 := by
  have q : (ray answer).atX t - site t = (3/2-Real.sqrt 2) • J diag := by
    change elbow answer + t • diag - _ = _
    rw [elbow_pt]
    ext <;> simp [site,pt,J] <;> ring
  have h := axis_deviation m p
  have k : |dot T.u (J diag)|≤1 := by
    have d := dot_expand dsq T.u T.u
    rw [dot_comm T.u]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    unfold Tile.unit at p
    linarith only [p,d,sq_nonneg (dot diag T.u)]
  have z : |dot T.u ((ray answer).atX t - site t)| ≤ 9/100 := by
    rw [q,dot_smul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) k).trans (abs_le.mpr
      ⟨by linarith only [rr.2],by linarith only [rr.1]⟩)
  rw [dot_sub] at z
  rw [coord,dot_sub,abs_lt]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp z).1,(abs_le.mp z).2]

theorem follow (m : Box T.z (site t) (1/20)) (p : T.unit) (k : Tilt T.u) :
    Cross (ray answer) T t := by
  have u : 865/1000 ≤ proj (ray answer) T := k.front
  refine ⟨p,by linarith only [u],?_,route_tick m p⟩
  have h := axis_deviation m (show dot (J diag) (J diag)=1 by rw [dot_JJ,dsq])
  rw [site,across_pt] at h
  change |dot (J diag) (elbow answer-T.z)|+|dot (J diag) T.u|/2 < _
  rw [dot_sub,elbow_pt,across_pt]
  have z : |-Real.sqrt 2 - dot (J diag) T.z| ≤ 157/1000 := by
    rw [abs_le]
    constructor <;> linarith only [rr.1,rr.2,(abs_le.mp h).1,(abs_le.mp h).2]
  linarith only [z,k.turn,u]

end Wide

end Gobel
