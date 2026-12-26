import RivalLine

noncomputable section
namespace Rival29
open Sq29

namespace Star
variable {x y a b : ℝ} {T U : Tile} {v w : V}

theorem disk (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a*a+b*b=1) (h : x*x+y*y ≤ 5/4)
    (g : (a+b+1)/2 ≤ a*x+b*y) : 1 ≤ x ∨ 1 ≤ y := by
  by_contra! q
  have m : a ≤ 1 := by linarith only [e,sq_nonneg (a-1),sq_nonneg b]
  have n : b ≤ 1 := by linarith only [e,sq_nonneg (b-1),sq_nonneg a]
  have s : 1/2 < x := by
    by_contra! bad
    have u := mul_le_mul_of_nonneg_left bad ha
    rcases hb.eq_or_lt with i|i
    · subst b; linarith only [u,g]
    linarith only [u,g,n,mul_lt_mul_of_pos_left q.2 i]
  have t : 1/2 < y := by
    by_contra! bad
    have u := mul_le_mul_of_nonneg_left bad hb
    rcases ha.eq_or_lt with i|i
    · subst a; linarith only [u,g]
    linarith only [u,g,m,mul_lt_mul_of_pos_left q.1 i]
  have c := mul_pos (sub_pos.mpr s) (sub_pos.mpr q.1)
  have d := mul_pos (sub_pos.mpr t) (sub_pos.mpr q.2)
  have r : (x-1/2)^2+(y-1/2)^2 < 1/4 := by linarith only [h,c,d]
  linarith only [r,e,g,sq_nonneg (x-1/2-a/2),sq_nonneg (y-1/2-b/2)]

def Short (v : V) := dot v v ≤ 5/4
def Reaches (w v : V) := 1 ≤ |dot w v| ∨ 1 ≤ |dot (J w) v|

/-- Every nearby centre already needs one of the central tile's
    axes, even when the actual separation uses the other tile. -/
theorem necessary (t : T.unit) (u : U.unit) (o : Apart T U)
    (h : Short (U.z-T.z)) : Reaches T.u (U.z-T.z) := by
  obtain ⟨n,a,s⟩ := axis_separation t u o
  have b : dot n n = 1 := a.elim (fun j => j.norm t) (fun j => j.norm u)
  have w := at_least u b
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

theorem parallel {z : V} (e : dot w w=1) (h : Reaches w v) :
    Apart ⟨z,w⟩ ⟨z+v,w⟩ := by
  have pick (n : V) (r : Axis w n) (g : 1 ≤ |dot n v|) : Apart ⟨z,w⟩ ⟨z+v,w⟩ := by
    apply apart_of_axis (show (Tile.mk z w).unit from e)
      (show (Tile.mk (z+v) w).unit from e) (r.ne e)
    have a := own (T:=⟨z,w⟩) e r
    change width w n = 1/2 at a
    change width w n + width w n ≤ |dot n (z-(z+v))|
    rw [a,show z-(z+v) = -v by simp,dot_neg,abs_neg]
    linarith only [g]
  exact h.elim (pick w (Or.inl rfl)) (pick (J w) (Or.inr (Or.inr (Or.inl rfl))))

theorem free_end (e : dot w w=1) (s : Short v) (z : V) :
    (∃ U : Tile, U.z=z+v ∧ U.unit ∧ Apart ⟨z,w⟩ U) ↔ Reaches w v := by
  constructor
  · rintro ⟨U,r,f,g⟩
    have q : U.z-(Tile.mk z w).z=v := by rw [r]; exact add_sub_cancel_left z v
    have m := necessary (T:=⟨z,w⟩) e f g (by rw [q];exact s)
    rw [q] at m
    exact m
  · exact fun h => ⟨⟨z+v,w⟩,rfl,e,parallel e h⟩
end Star

end Rival29
