import Complete40

/-! Independent client statement with closed sets in the ordinary uncentred
board. In particular the conclusion is equality tile by tile. -/
noncomputable section
namespace CheckForty
open Set

def pieces (o : Fin 40 → ℝ × ℝ) (t : Fin 40 → ℝ) (i : Fin 40) : Set (ℝ × ℝ) :=
  (fun x : ℝ × ℝ =>
    ((o i).1 + x.1 * Real.cos (t i) - x.2 * Real.sin (t i),
     (o i).2 + x.1 * Real.sin (t i) + x.2 * Real.cos (t i))) ''
    (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

def legal (L : ℝ) (P : Fin 40 → Set (ℝ × ℝ)) :=
  (∀ i, P i ⊆ Icc 0 L ×ˢ Icc 0 L) ∧
  ∀ i j, i ≠ j → Disjoint (interior (P i)) (interior (P j))

theorem minimum_and_uniqueness :
    IsLeast {L : ℝ | ∃ o t, legal L (pieces o t)} (4+2*Real.sqrt 2) ∧
    ∀ o t a b, legal (4+2*Real.sqrt 2) (pieces o t) →
      legal (4+2*Real.sqrt 2) (pieces a b) →
      ∃ σ : Fin 40 ≃ Fin 40, ∀ i, pieces o t i = pieces a b (σ i) := by
  refine ⟨Gobel.Equality.least_from_supply,?_⟩
  intro o t a b p q
  exact Packing40.unique (o:=o) (θ:=t) (o':=a) (θ':=b) p q

end CheckForty
#print axioms CheckForty.minimum_and_uniqueness
