import WideSelect

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

variable {P : Plan}

theorem mirror_ground (h : A.unit) (f : A.fits L)
    (g : Box A.z (-(loc (1/2) x)) (1/20)) :
    Ground (swT (cwT (cwT A))) x L := by
  refine ⟨mirror_unit (C:=A) h,sw_fits (cw_fits (cw_fits f)),?_⟩
  simp only [Box,loc,Prod.fst_neg,Prod.snd_neg] at g
  simp only [Box,swT,cwT,cw,sw,loc]
  constructor
  · rw [show -A.z.2 - (x-answer/2) = -(A.z.2 - -(x-answer/2)) by ring,abs_neg]
    exact g.2
  · rw [show -A.z.1 - (1/2-answer/2) = -(A.z.1 - -(1/2-answer/2)) by ring,abs_neg]
    exact g.1

theorem Selected.west (p : Selected P L) (l : L<answer) :
    ∃ q, Paid q ∧ ¬(P (mid 0 0)).inner q := by
  obtain ⟨q,h,g⟩ := arm_gain (A:=P (corner 0 0)) (B:=P (corner 0 1)) (C:=P (corner 0 2)) l
    ⟨p.val _,p.fits _,p.pos (corner 0 0) (by decide)⟩
    ⟨p.val _,p.fits _,p.pos (corner 0 1) (by decide)⟩
    ⟨p.val _,p.fits _,p.pos (corner 0 2) (by decide)⟩
    (p.apart (corner 0 0) (by decide) (corner 0 1) (by decide) (by decide))
    (p.apart (corner 0 1) (by decide) (corner 0 2) (by decide) (by decide))
  exact ⟨q,g,Rival29.outside (p.val _) (p.val _)
    (p.apart (mid 0 0) (by decide) (corner 0 2) (by decide) (by decide)) h⟩

theorem Selected.east (p : Selected P L) (l : L<answer) :
    ∃ q, Paid q ∧ ¬(P (mid 3 0)).inner (rev q) := by
  obtain ⟨q,h,g⟩ := arm_gain (A:=far P 0) (B:=far P 3) (C:=far P 5) l
    (mirror_ground (p.val _) (p.fits _) (p.pos (corner 2 0) (by decide)))
    (mirror_ground (p.val _) (p.fits _) (p.pos (corner 2 3) (by decide)))
    (mirror_ground (p.val _) (p.fits _) (p.pos (corner 2 5) (by decide)))
    (sw_apart (cw_apart (cw_apart
      (p.apart (corner 2 0) (by decide) (corner 2 3) (by decide) (by decide)))))
    (sw_apart (cw_apart (cw_apart
      (p.apart (corner 2 3) (by decide) (corner 2 5) (by decide) (by decide)))))
  exact ⟨q,g,Rival29.outside (p.val _) (p.val _)
    (p.apart (mid 3 0) (by decide) (corner 2 5) (by decide) (by decide))
    (flip_offer (A:=P (corner 2 5)) h)⟩

end Wide

end Gobel
