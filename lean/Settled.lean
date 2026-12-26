import Group
import Sq29.SearchSound
import Sq29.Global.Realize

/-! If the search closes for a set of marks, no packing owns all marks of this set.
Other tiles may be anywhere. This is the step from a group to all classes that contain it. -/
namespace Sq29.Forty
open Discrete

private theorem coarse_ok : Global.checkGrid coarse = true := by decide +kernel
private theorem medium_ok : Global.checkGrid medium = true := by decide +kernel
private theorem fine_ok : Global.checkGrid fine = true := by decide +kernel

theorem grid_good (k : Nat) : Global.Good (grid k) := by
  unfold grid
  split
  · exact Global.good_of_checked coarse_ok
  · exact Global.good_of_checked medium_ok
  · exact Global.good_of_checked fine_ok

theorem grid_nonzero (k : Nat) : (grid k).q ≠ 0 := by
  unfold grid
  split <;> decide +kernel

theorem settled {L : ℝ} (hL : L ≤ Global.board) {k limit : Nat} {ms : Array Nat}
    (h : closes k limit ms = true) {m : Nat} (hm : m ∈ ms) {A : Active} {F : Label → Sq29.Tile}
    (sub : ∀ i, enabled m i = true → A i = true) (P : Global.Placed L A F) : False := by
  unfold closes at h
  simp only [Bool.and_eq_true] at h
  have ready : Ready (grid k) := ⟨grid_nonzero k, h.1⟩
  obtain ⟨p, hp, -, -⟩ := (P.subset sub).realize (grid_good k) hL
  have c := classify_sound (g := grid k) (ref := marks) (capture := false) (plan := plan limit) ready
    (Array.all_eq_true_iff_forall_mem.mp h.2 m hm)
  exact Bool.false_ne_true (c p hp).1

end Sq29.Forty

#print axioms Sq29.Forty.settled
