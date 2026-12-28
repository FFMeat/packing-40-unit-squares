import Core40

/-! A weakly outward motion already hits a closed side on its seam. Thus
normal positions are bounded in the other direction before the centre count
is used a second time. Here the west side is u negative, not x negative. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {F : Board} {k j : Fin 40} {i : I} {z : V}

structure West (F : Board) (i : I) (j : Fin 40) : Prop where
  taken : ¬ Free (F j).z
  tangent : vv (F j).z = h i
  normal : |uu (F j).z+3/2| ≤ 71/1000
  filled : ∀ z, |uu z-uu (F j).z| ≤ 1/2 → |vv z-h i| ≤ 1/2 → (F j).closed z

theorem west_row (s : Supply) (p : Packing answer F) (i : I) : ∃ j, West F i j := by
  have d := flip_pack (turn_pack p)
  obtain ⟨j,w,a,b,c⟩ := row s d i
  refine ⟨j,fun t => t.turn.flip _ (slot_border _ (row_slot i)) w,?_,?_,?_⟩
  · simpa only [flipped,turned,uu_sw,uu_cw] using b
  · simpa only [flipped,turned,vv_sw,vv_cw,neg_neg] using c
  intro z x y
  have g : (flip (turn F) j).closed (sw (cw z)) := by
    apply closed_diag (d.1 j).1 a
    · rwa [b,uu_sw,uu_cw]
    · simpa only [flipped,turned,vv_sw,vv_cw,neg_neg] using x
  have q := cw_closed (A:=F j) (sw_closed (A:=turn F j) g)
  simpa [cw,J,sw] using q

theorem west_miss (p : Packing answer F) (f : Free (F k).z) (w : West F i j)
    (a : |uu z-uu (F j).z| ≤ 1/2) (b : |vv z-h i| ≤ 1/2) : ¬(F k).inner z := by
  have d : k ≠ j := by rintro rfl; exact w.taken f
  exact Rival29.outside (p.1 k).1 (p.1 j).1 (p.2 _ _ d) (w.filled _ a b)

theorem no_outward (s : Supply) (p : Packing answer F) (w : West F i j)
    (c : |h i| = 1/2) : -(3/2) ≤ uu (F j).z := by
  by_contra! b
  obtain ⟨k,f,a⟩ := outer_exists s p
  let t := uu (F j).z+3/2
  have l : -(71/1000) ≤ t := (abs_le.mp w.normal).1
  have u : t < 0 := by unfold t; linarith only [b]
  let r := 2 + Real.sqrt 2 * t / 2
  have lo : 19/10 ≤ r := by
    unfold r
    linarith only [rr.2,mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg 2)]
  have hi : r < 2 := by
    unfold r
    linarith only [mul_neg_of_pos_of_neg (show 0 < Real.sqrt 2 by positivity) u]
  have m : uu (loc r r) = uu (F j).z-1/2 := by
    apply mul_left_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
    have g := sum_uv (loc r r)
    rw [xy_loc,yy_loc] at g
    unfold r t answer at g
    linarith only [g]
  have n : vv (loc r r) = 0 := by simp [vv,loc,dot,J,diag]
  apply west_miss p f w _ _ (inner_sliver s p f a lo hi)
  · rw [m,abs_le]; constructor <;> linarith
  · rw [n,zero_sub,abs_neg,c]

theorem middle_span (a : |vv z| ≤ 1) :
    ∃ i : I, |h i| = 1/2 ∧ |vv z-h i| ≤ 1/2 := by
  rw [abs_le] at a
  rcases le_total (vv z) 0 with l|l
  · exact ⟨1,by rw [gh1]; norm_num,by rw [gh1,abs_le]; constructor <;> linarith⟩
  · exact ⟨2,by rw [gh2]; norm_num,by rw [gh2,abs_le]; constructor <;> linarith⟩

theorem inner_min (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (e : Inner (F k).z) : -(1/2) ≤ uu (F k).z := by
  by_contra! bad
  let z := pt (-1) (vv (F k).z)
  obtain ⟨i,c,b⟩ := middle_span (z:=z) (by rw [vv_pt]; linarith only [e.2])
  obtain ⟨j,w⟩ := west_row s p i
  have u := no_outward s p w c
  apply west_miss p f w _ b
  · apply disk_inner (p.1 k).1
    rw [d2_tilt,uu_pt,vv_pt]
    nlinarith only [bad,(abs_le.mp e.1).1]
  · rw [uu_pt,abs_le]
    constructor <;> linarith only [u,(abs_le.mp w.normal).2]

theorem Inner.turn (a : Inner z) : Inner (cw z) := by
  rw [Inner,uu_cw,vv_cw,abs_neg]
  exact ⟨a.2,a.1⟩

theorem tight (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (e : Inner (F k).z) : |uu (F k).z| ≤ 1/2 ∧ |vv (F k).z| ≤ 1/2 := by
  have a := inner_min s p f e
  have b := inner_min s (turn_pack p) f.turn e.turn
  have c := inner_min s (turn_pack (turn_pack p)) f.turn.turn e.turn.turn
  have d := inner_min s (turn_pack (turn_pack (turn_pack p))) f.turn.turn.turn e.turn.turn.turn
  simp only [turned,uu_cw,vv_cw] at b c d
  exact ⟨abs_le.mpr ⟨a,by linarith only [c]⟩,abs_le.mpr ⟨b,by linarith only [d]⟩⟩

end Gobel.Equality
#print axioms Gobel.Equality.no_outward
#print axioms Gobel.Equality.tight
