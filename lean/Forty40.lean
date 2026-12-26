import Finish
import Known.K0
import Known.K1
import Known.K2
import Known.K3

/-! The case of 40 squares with the second finite check done. Two checks are left: the groups and the cover of the sets. -/
namespace Sq29.Forty

theorem known_ok : ∀ h ∈ known, boxes 2 200 #[full ^^^ h] = true := by
  have e : known.map (full ^^^ ·) = [35184065347583, 35183796912127, 35184065314815, 35183796879359] := by decide +kernel
  intro h hh
  have := List.mem_map_of_mem (f := (full ^^^ ·)) hh
  rw [e] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q|q|q|q <;> rw [q]
  · exact known0
  · exact known1
  · exact known2
  · exact known3

/-- **`4+2√2` is the least side for 40 unit squares, if the groups `bs` close and leave no set of five marks.** -/
theorem forty_of_groups {bs : List Batch} (ok : ∀ b ∈ bs, b.ok = true) (t : avoid known 5 45 (allImages bs) 0 = true) :
    IsLeast {L : ℝ | ∃ T : Fin 40 → Sq29.Tile, Packing L T} (4+2*Real.sqrt 2) :=
  least ok known_ok t

end Sq29.Forty

#print axioms Sq29.Forty.least
#print axioms Sq29.Forty.known_ok
#print axioms Sq29.Forty.forty_of_groups
