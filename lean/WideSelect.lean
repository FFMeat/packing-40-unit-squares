import WideFour

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

variable {ι : Type} {F : ι → Tile} {P : Plan}

def slots : Finset Idx := {corner 0 0,corner 0 1,corner 0 2,mid 0 0,mid 1 0,mid 2 0,
  mid 3 0,corner 2 5,corner 2 3,corner 2 0}

def Covers (F : ι → Tile) : Prop :=
  ∀ i ∈ slots, ∃ j, Box (F j).z (ref i).z (1/20)

structure Selected (P : Plan) (L : ℝ) : Prop where
  val : ∀ i, (P i).unit
  fits : ∀ i, (P i).fits L
  pos : ∀ i ∈ slots, Box (P i).z (ref i).z (1/20)
  apart : ∀ i ∈ slots, ∀ j ∈ slots, i ≠ j → Apart (P i) (P j)

theorem slots_size : slots.card = 10 := by decide +kernel

theorem disjoint {i j : Idx} (p : Box z (ref i).z (1/20)) (q : Box z (ref j).z (1/20))
    (b : i≠j) : False := by
  obtain ⟨n,h,g⟩ := axis_separation (scene i) (scene j) (feasible.2 i j b)
  have k := h.elim (fun r => r.norm (scene i)) (fun r => r.norm (scene j))
  have r := Rival29.at_least (scene i) k
  have s := Rival29.at_least (scene j) k
  have u := (abs_le.mp (dot_error p (unit_box k))).2
  have v := (abs_le.mp (dot_error q (unit_box k))).1
  rw [Separates,dot_sub,dot_comm n (ref j).z,dot_comm n (ref i).z] at g
  linarith only [r,s,u,v,g]

theorem assign (p : Packing L F) (q : Covers F) :
    ∃ f : Idx → ι, Selected (F ∘ f) L := by
  obtain ⟨i,_⟩ := q (mid 0 0) (by decide)
  let : Nonempty ι := ⟨i⟩
  unfold Covers at q
  choose! f g using q
  refine ⟨f,fun u => (p.1 (f u)).1,fun u => (p.1 (f u)).2,g,?_⟩
  intro u h v k b
  apply p.2
  intro e
  have m := g u h
  rw [e] at m
  exact disjoint m (g v k) b

end Wide

end Gobel
