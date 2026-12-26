import Unlabelled

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

variable {U : Tile}

theorem disk (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a*a+b*b=1) (h : x*x+y*y ≤ 653/500)
    (g : (a+b+1)/2 ≤ a*x+b*y) : 99/100 ≤ x ∨ 99/100 ≤ y := by
  by_contra! q
  have m : a ≤ 1 := by linarith only [e,sq_nonneg (a-1),sq_nonneg b]
  have n : b ≤ 1 := by linarith only [e,sq_nonneg (b-1),sq_nonneg a]
  have s : 1/2 < x := by
    by_contra! bad
    have u := mul_le_mul_of_nonneg_left bad ha
    rcases hb.eq_or_lt with i|i
    · subst b; linarith only [u,g]
    linarith only [u,g,n,hb,mul_lt_mul_of_pos_left q.2 i]
  have t : 1/2 < y := by
    by_contra! bad
    have u := mul_le_mul_of_nonneg_left bad hb
    rcases ha.eq_or_lt with i|i
    · subst a; linarith only [u,g]
    linarith only [u,g,m,ha,mul_lt_mul_of_pos_left q.1 i]
  have f : 1/4 ≤ (x-1/2)^2+(y-1/2)^2 := by
    linarith only [e,g,sq_nonneg (x-1/2-a/2),sq_nonneg (y-1/2-b/2)]
  have lo : 149/100 ≤ x+y := by
    by_contra! v
    have r := mul_nonneg (sub_nonneg.mpr s.le) (sub_nonneg.mpr t.le)
    linarith only [f,r,v,mul_nonneg (show 0≤x+y-1 by linarith) (sub_nonneg.mpr v.le)]
  have hi : x+y ≤ 389/250 := by linarith only [f,h]
  linarith only [f,mul_nonneg (sub_nonneg.mpr q.1.le) (sub_nonneg.mpr q.2.le),
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),hi]

def Short (v : V) := dot v v ≤ 653/500
def Reaches (w v : V) := 99/100 ≤ |dot w v| ∨ 99/100 ≤ |dot (J w) v|

theorem necessary (t : T.unit) (u : U.unit) (o : Apart T U)
    (h : Short (U.z-T.z)) : Reaches T.u (U.z-T.z) := by
  obtain ⟨n,a,s⟩ := axis_separation t u o
  have b : dot n n = 1 := a.elim (fun j => j.norm t) (fun j => j.norm u)
  have w := Rival29.at_least u b
  unfold Separates at s
  rw [width,dot_comm n T.u,dot_comm n (J T.u),dot_expand t n (U.z-T.z)] at s
  apply disk (abs_nonneg (dot T.u n)) (abs_nonneg (dot (J T.u) n))
  · rw [← sq,← sq,sq_abs,sq_abs]
    linarith only [dot_expand t n n,b]
  · rw [← sq,← sq,sq_abs,sq_abs]
    unfold Short at h
    linarith only [dot_expand t (U.z-T.z) (U.z-T.z),h]
  · have x := le_abs_self (dot T.u n*dot T.u (U.z-T.z))
    have y := le_abs_self (dot (J T.u) n*dot (J T.u) (U.z-T.z))
    rw [abs_mul] at x y
    linarith only [s,w,x,y]

end Wide

end Gobel
