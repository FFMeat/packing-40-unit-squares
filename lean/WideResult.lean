import WideArms

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

variable {P : Plan}

theorem Selected.row (p : Selected P L) (i : I) : Loose (P (mid i 0)) (h i+2) := by
  have m : mid i 0 ∈ slots := by fin_cases i <;> decide
  refine ⟨p.val _,?_⟩
  rw [site,add_sub_cancel_right,← gh0]
  exact p.pos (mid i 0) m

theorem obstruction (p : Selected P L) : answer ≤ L := by
  by_contra! l
  obtain ⟨u,b,g⟩ := p.west l
  obtain ⟨v,c,t⟩ := p.east l
  have w := p.row 0
  have x := p.row 1
  have y := p.row 2
  have z := p.row 3
  rw [gh0,show -(3/2:ℝ)+2=1/2 by norm_num] at w
  rw [gh1,show -(1/2:ℝ)+2=3/2 by norm_num] at x
  rw [gh2,show (1/2:ℝ)+2=5/2 by norm_num] at y
  rw [gh3,show (3/2:ℝ)+2=7/2 by norm_num] at z
  exact four w x y z
    (p.apart (mid 0 0) (by decide) (mid 1 0) (by decide) (by decide))
    (p.apart (mid 1 0) (by decide) (mid 2 0) (by decide) (by decide))
    (p.apart (mid 2 0) (by decide) (mid 3 0) (by decide) (by decide)) b c g t

theorem ten_bound {ι : Type} {F : ι → Tile} (p : Packing L F) (h : Covers F) :
    4+2*Real.sqrt 2 ≤ L := by
  obtain ⟨_,k⟩ := assign p h
  exact obstruction k

theorem minimum {n : ℕ} (a : 10 ≤ n) (b : n ≤ 40) :
    IsLeast {L : ℝ | ∃ F : Fin n → Tile, Packing L F ∧ Covers F} (4+2*Real.sqrt 2) := by
  have l : slots.card ≤ n := slots_size.le.trans a
  obtain ⟨s,d,k⟩ := Finset.exists_superset_card_eq l (b.trans count.ge)
  let e : (↥s) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using k)
  refine ⟨⟨fun i => ref (e.symm i).val,⟨fun i => feasible.1 _,fun i j m =>
    feasible.2 _ _ (Subtype.val_injective.ne (e.symm.injective.ne m))⟩,?_⟩,?_⟩
  · intro i r
    refine ⟨e ⟨i,d r⟩,?_⟩
    simp [Box]
  · rintro t ⟨F,h,g⟩
    exact ten_bound h g

theorem forty :
    IsLeast {L : ℝ | ∃ F : Fin 40 → Tile, Packing L F ∧ Covers F} (4+2*Real.sqrt 2) :=
  minimum (by decide) le_rfl

end Wide

end Gobel
