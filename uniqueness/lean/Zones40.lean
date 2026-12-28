import Edges40

/-! The remaining centres occupy only eight regions of diameter less than one.
Disk tests avoid any assumptions of general position or connectivity. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {F : Board} {k : Fin 40}

theorem first_depth (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (e : yy (F k).z ≤ 1) : 3+49/100 < xy (F k).z := by
  have d := depths (p.1 k).1 (p.1 k).2
  let z := loc (xy (F k).z-49/100) (yy (F k).z)
  by_contra! b
  apply wall_avoid (z:=z) s p f
  · rw [xy_loc]; linarith only [d.1]
  · rw [xy_loc]; linarith only [b]
  · rw [yy_loc]; linarith only [d.2.2.1]
  · exact (yy_loc _ _).trans_le e
  apply disk_inner (p.1 k).1
  rw [d2_cart,xy_loc,yy_loc]
  linarith

theorem floor_gap (s : Supply) (p : Packing answer F) (f : Free (F k).z) :
    1 < yy (F k).z := by
  by_contra! b
  have r := first_depth s p f b
  have t := first_depth s (flip_pack (turn_pack p)) f.turn.flip b
  simp only [flipped,turned,xy_sw,yy_cw] at t
  unfold answer at t
  linarith only [r,t,rr.2]

theorem floor_min (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (e : xy (F k).z ≤ 3) : 3/2 ≤ yy (F k).z := by
  by_contra! b
  have d := depths (p.1 k).1 (p.1 k).2
  have r := floor_gap s p f
  apply wall_avoid (z:=loc (xy (F k).z) 1) s p f
  · rw [xy_loc]; linarith only [d.1]
  · rwa [xy_loc]
  · rw [yy_loc]; norm_num
  · rw [yy_loc]
  apply disk_inner (p.1 k).1
  rw [d2_cart,xy_loc,yy_loc]
  nlinarith only [r,b]

def Outer (z : V) :=
  3/2 ≤ xy z ∧ xy z ≤ 19/10 ∧ 3/2 ≤ yy z ∧ yy z ≤ 19/10

def Inner (z : V) := |uu z| ≤ 571/1000 ∧ |vv z| ≤ 571/1000

theorem to_corner (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (h : uu (F k).z ≤ -1929/1000) : Outer (F k).z := by
  have x : 1 < xy (F k).z := floor_gap s (flip_pack p) f.flip
  have y := floor_gap s p f
  have g := sum_uv (F k).z
  unfold answer at g
  have m : xy (F k).z + yy (F k).z ≤ 4101/1000 := by
    linarith only [g,rr.2,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]
  have t := sub_uv (F k).z
  have v : |vv (F k).z| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [x,y,m,t,rr.1]
  have a : uu (F k).z + 499/1000 < -1929/1000 := by
    by_contra! b
    apply band_avoid (z:=pt (vv (F k).z) (uu (F k).z + 499/1000)) s
      (flip_pack (turn_pack p)) f.turn.flip
    · rwa [uu_pt]
    · rwa [vv_pt]
    · rw [vv_pt]; linarith only [h]
    apply disk_inner ((flip_pack (turn_pack p)).1 k).1
    simp only [d2_tilt,uu_pt,vv_pt,flipped,turned,uu_sw,uu_cw,vv_sw,vv_cw,neg_neg]
    linarith
  have c : xy (F k).z + yy (F k).z ≤ 34/10 := by
    linarith only [g,rr.1,mul_le_mul_of_nonneg_left a.le (Real.sqrt_nonneg 2)]
  have r := floor_min s p f (by linarith only [c,y])
  have l : 3/2 ≤ xy (F k).z :=
    floor_min s (flip_pack p) f.flip (by rw [flipped,xy_sw]; linarith only [c,x])
  exact ⟨l,by linarith only [c,r],r,by linarith only [c,l]⟩

theorem inside_lower (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (u : |uu (F k).z| ≤ 1071/1000) (v : |vv (F k).z| ≤ 1071/1000) :
    -(571/1000) ≤ vv (F k).z := by
  by_contra! b
  apply band_avoid (z:=pt (uu (F k).z) (-1071/1000)) s p f
  · rw [uu_pt]; linarith only [u]
  · rw [vv_pt]; norm_num
  · rw [vv_pt]
  apply disk_inner (p.1 k).1
  rw [d2_tilt,uu_pt,vv_pt]
  nlinarith only [b,(abs_le.mp v).1]

theorem to_inner (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (u : |uu (F k).z| ≤ 1071/1000) (v : |vv (F k).z| ≤ 1071/1000) : Inner (F k).z := by
  have a := inside_lower s p f u v
  have b := inside_lower s (flip_pack p) f.flip (by simpa only [flipped,uu_sw] using u) (by simpa only [flipped,vv_sw,abs_neg] using v)
  have c := inside_lower s (turn_pack p) f.turn (by simpa only [turned,uu_cw] using v) (by simpa only [turned,vv_cw,abs_neg] using u)
  have d := inside_lower s (flip_pack (turn_pack p)) f.turn.flip (by simpa only [flipped,turned,uu_sw,uu_cw] using v) (by
    simpa only [flipped,turned,vv_sw,vv_cw,neg_neg] using u)
  simp only [flipped,turned,vv_sw,vv_cw,neg_neg] at b c d
  exact ⟨abs_le.mpr ⟨d,by linarith only [c]⟩,abs_le.mpr ⟨a,by linarith only [b]⟩⟩

theorem large_neg (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (a : uu (F k).z ≤ -(1071/1000)) (b : |vv (F k).z| ≤ -uu (F k).z) :
    Outer (F k).z := by
  apply to_corner s p f
  by_contra! bad
  have d := flip_pack (turn_pack p)
  apply band_avoid s d f.turn.flip _ _ _ (center_inner _)
  · rw [flipped,turned,uu_sw,uu_cw]
    linarith only [b,bad]
  · rw [flipped,turned,vv_sw,vv_cw,neg_neg]; exact bad.le
  · rw [flipped,turned,vv_sw,vv_cw,neg_neg]; linarith only [a]

theorem classify (s : Supply) (p : Packing answer F) (f : Free (F k).z) :
    Inner (F k).z ∨ Outer (F k).z ∨ Outer (cw (F k).z) ∨
    Outer (cw (cw (F k).z)) ∨ Outer (cw (cw (cw (F k).z))) := by
  by_cases h : |uu (F k).z| ≤ 1071/1000 ∧ |vv (F k).z| ≤ 1071/1000
  · exact Or.inl (to_inner s p f h.1 h.2)
  rw [abs_le,abs_le] at h
  right
  rcases le_total |uu (F k).z| |vv (F k).z| with e|e
  · rcases le_total (vv (F k).z) 0 with v|v
    · rw [abs_of_nonpos v,abs_le] at e
      refine Or.inr (Or.inl (large_neg s (turn_pack p) f.turn ?_ ?_))
      · rw [turned,uu_cw]; grind
      · rw [turned,vv_cw,abs_neg,uu_cw,abs_le]; exact e
    · rw [abs_of_nonneg v,abs_le] at e
      refine Or.inr (Or.inr (Or.inr (large_neg s (turn_pack (turn_pack (turn_pack p))) f.turn.turn.turn ?_ ?_)))
      · simp only [turned,uu_cw,vv_cw]; grind
      · simp only [turned,uu_cw,vv_cw,neg_neg,abs_le]; exact e
  · rcases le_total (uu (F k).z) 0 with u|u
    · rw [abs_of_nonpos u] at e
      exact Or.inl (large_neg s p f (by rw [abs_le] at e; grind) e)
    · rw [abs_of_nonneg u,abs_le] at e
      refine Or.inr (Or.inr (Or.inl (large_neg s (turn_pack (turn_pack p)) f.turn.turn ?_ ?_)))
      · simp only [turned,uu_cw,vv_cw]; grind
      · simp only [turned,uu_cw,vv_cw,neg_neg,abs_neg,abs_le]; exact e

end Gobel.Equality
#print axioms Gobel.Equality.to_corner
#print axioms Gobel.Equality.classify
