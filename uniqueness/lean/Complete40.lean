import Recover40
import Expose40
import Full40
import Statement40

/-! Apply the already evaluated finite theorems once, with no change of the
board or the placements. Return to arbitrary translations, real angles and
topological interiors of the original closed square. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Forty

theorem windows : Supply :=
  supply_if batches_ok known_ok none_left

theorem depth_bound {L : ℝ} {F : Board} (q : L ≤ answer) (p : Packing L F)
    (s : Supply) : answer ≤ L := by
  have a : Packing answer F := by
    refine ⟨fun i => ⟨(p.1 i).1,fun v m => ?_⟩,p.2⟩
    obtain ⟨x,y⟩ := (p.1 i).2 v m
    exact ⟨x.trans (by linarith only [q]),y.trans (by linarith only [q])⟩
  obtain ⟨i,h⟩ := bottom2 s a
  have b := (Sq29.fits_iff.mp (p.1 i).2).2
  have k := Rival29.at_least (p.1 i).1 (show dot ey ey = 1 by norm_num [dot,ey])
  rw [h] at b
  change |1/2-answer/2|+width (F i).u ey ≤ L/2 at b
  linarith only [k,b,neg_le_abs (1/2-answer/2)]

theorem least_from_supply : IsLeast {L : ℝ | Packing40.Fits L} (4+2*Real.sqrt 2) := by
  obtain ⟨G,p,_⟩ := Gobel.construct
  apply Packing40.least_iff.mp
  refine ⟨⟨G,p⟩,?_⟩
  rintro L ⟨F,h⟩
  exact (le_total L answer).elim (fun l => depth_bound l h windows) id

theorem rigidity (F : Board) (p : Packing answer F) :
    ∃ f : Idx ≃ Fin 40, ∀ i,
      (F (f i)).z = (ref i).z ∧ Axis (F (f i)).u (ref i).u ∧
      ∀ x, (F (f i)).closed x ↔ (ref i).closed x :=
  rigidity_of_supply windows p
end Gobel.Equality

namespace Packing40
open Gobel

def reference_square (i : Idx) : Set (ℝ × ℝ) :=
  {x | (ref i).closed (x-shift answer)}

def Arrangement (o : Fin 40 → ℝ × ℝ) (θ : Fin 40 → ℝ) : Prop :=
  (∀ i, square (o i) (θ i) ⊆ board (4+2*Real.sqrt 2)) ∧
    ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i)))
      (interior (square (o j) (θ j)))

theorem eq_gobel {o : Fin 40 → ℝ × ℝ} {θ : Fin 40 → ℝ} (p : Arrangement o θ) :
    ∃ f : Idx ≃ Fin 40, ∀ i, square (o (f i)) (θ (f i)) = reference_square i := by
  obtain ⟨f,h⟩ := Gobel.Equality.rigidity _ ((packing_iff answer o θ).mp p)
  refine ⟨f,fun i => ?_⟩
  ext x
  have m := (mem_square answer (o (f i)) (θ (f i)) (x-shift answer)).trans
    ((h i).2.2 (x-shift answer))
  rw [sub_add_cancel] at m
  exact m

theorem unique {o o' : Fin 40 → ℝ × ℝ} {θ θ' : Fin 40 → ℝ}
    (p : Arrangement o θ) (q : Arrangement o' θ') :
    ∃ f : Fin 40 ≃ Fin 40, ∀ i,
      square (o i) (θ i) = square (o' (f i)) (θ' (f i)) := by
  obtain ⟨f,a⟩ := eq_gobel p
  obtain ⟨g,b⟩ := eq_gobel q
  refine ⟨f.symm.trans g,fun i => ?_⟩
  simpa only [f.apply_symm_apply,Equiv.trans_apply] using
    (a (f.symm i)).trans (b (f.symm i)).symm

end Packing40
#print axioms Gobel.Equality.windows
#print axioms Gobel.Equality.depth_bound
#print axioms Gobel.Equality.least_from_supply
#print axioms Gobel.Equality.rigidity
#print axioms Packing40.eq_gobel
#print axioms Packing40.unique
