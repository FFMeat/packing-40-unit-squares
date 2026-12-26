import Reference
import Recovery
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace Gobel
open Sq29

variable {A B : Tile} {L : ℝ} {z : V} {F : Fin 40 → Tile}

/-- Each nominal centre has a witness. No common labelling is required. -/
def Hits (F : Fin 40 → Tile) := ∀ i, ∃ j, Box (F j).z (ref i).z tol

theorem conflict (a : A.unit) (b : B.unit) (f : Apart A B)
    (p : Box z A.z tol) (q : Box z B.z tol) : False := by
  obtain ⟨n,h,g⟩ := axis_separation a b f
  have k := h.elim (fun r => r.norm a) (fun r => r.norm b)
  have r := Rival29.at_least a k
  have s := Rival29.at_least b k
  have j := (abs_le.mp (dot_error p (unit_box k))).2
  have m := (abs_le.mp (dot_error q (unit_box k))).1
  rw [Separates,dot_sub,dot_comm n B.z,dot_comm n A.z] at g
  unfold tol at j m
  linarith only [r,s,j,m,g]

theorem sort_centres (h : Hits F) : ∃ f : Idx ≃ Fin 40, Marked (F ∘ f) := by
  choose j a using h
  have t : Function.Injective j := by
    intro i k e
    by_contra b
    have u := a i
    rw [e] at u
    exact conflict (scene i) (scene k) (feasible.2 i k b) u (a k)
  have m := (Fintype.bijective_iff_injective_and_card j).mpr
    ⟨t,by rw [count,Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective j m, a⟩

theorem unlabelled (p : Packing L F) (h : Hits F) (l : L≤answer) :
    L=answer ∧ ∃ f : Idx ≃ Fin 40, ∀ i,
      (F (f i)).z = (ref i).z ∧ Axis (F (f i)).u (ref i).u ∧
      ∀ x, (F (f i)).closed x ↔ (ref i).closed x := by
  obtain ⟨f,t⟩ := sort_centres h
  have q : Packing L (F ∘ f) :=
    ⟨fun i => p.1 (f i),fun i j m => p.2 _ _ (f.injective.ne m)⟩
  obtain ⟨e,w⟩ := fixed_angles q t l
  exact ⟨e,f,w⟩

theorem construct : ∃ F : Fin 40 → Tile, Packing answer F ∧ Hits F := by
  let e : Idx ≃ Fin 40 := Fintype.equivFinOfCardEq count
  refine ⟨ref ∘ e.symm,⟨fun i => feasible.1 _,fun i j m =>
    feasible.2 _ _ (e.symm.injective.ne m)⟩,fun i => ⟨e i,?_⟩⟩
  simp [Box,tol]

theorem isLeast_centres :
    IsLeast {L : ℝ | ∃ F : Fin 40 → Tile, Packing L F ∧ Hits F} (4+2*Real.sqrt 2) := by
  refine ⟨construct,?_⟩
  rintro L ⟨F,p,h⟩
  rcases le_total L answer with l|l
  · exact (unlabelled p h l).1.ge
  · exact l

end Gobel
