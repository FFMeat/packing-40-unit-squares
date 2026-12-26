import Mirrors
import BoxSound
import Cover
import Reference

/-! From the groups to all packings of 40 tiles. The finite checks are hypotheses of the last theorem:
the groups close (`closes`), the known classes have only empty leaves or leaves with the ten boxes (`boxes`),
and every set of five unused marks avoids a group or is known (`avoid`). -/
noncomputable section
namespace Sq29.Forty
open Global hiding Z2 Label
open Discrete (Label Active enabled)

/-! ### The test on sets of marks -/

theorem avoid_sound {H : List ℕ} : ∀ (k n : ℕ) (G : List ℕ) (u : ℕ), avoid H k n G u = true →
    ∀ U : Finset ℕ, U.card = k → (∀ x ∈ U, x < n) →
    (∃ S ∈ G, ∀ x ∈ U, S.testBit x = false) ∨ ∃ h ∈ H, ∀ x, h.testBit x = (u.testBit x || decide (x ∈ U)) := by
  -- one more mark `a` above the marks of `V`
  have join {u a : ℕ} {V U : Finset ℕ} (e : U = insert a V) {h : ℕ}
      (t : ∀ x, h.testBit x = ((u ||| 2^a).testBit x || decide (x ∈ V))) :
      ∀ x, h.testBit x = (u.testBit x || decide (x ∈ U)) := fun x => by
    rw [t, Nat.testBit_or, Nat.testBit_two_pow, e, Bool.or_assoc]
    congr 1
    rw [← Bool.decide_or, decide_eq_decide, Finset.mem_insert, eq_comm]
  intro k n G u
  induction k, n, G, u using avoid.induct with
  | case1 n G u =>
    intro t U c _
    rw [Finset.card_eq_zero] at c
    subst c
    rw [avoid, Bool.or_eq_true] at t
    rcases t with t|t
    · cases G with
      | nil => simp at t
      | cons S G => exact .inl ⟨S,by simp,by simp⟩
    · exact .inr ⟨u,by simpa using t,by simp⟩
  | case2 n G u =>
    intro t U c lt
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp c
    rw [avoid] at t
    have h := List.all_eq_true.mp t a (List.mem_range.mpr (lt a (by simp)))
    rw [Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨S,hS,q⟩ := List.any_eq_true.mp h
      exact .inl ⟨S,hS,by simpa using q⟩
    · exact .inr ⟨_,by simpa using h,join (a := a) (V := ∅) (by simp) (by simp)⟩
  | case3 k n G u ih =>
    intro t U c lt
    have ne : U.Nonempty := Finset.card_pos.mp (by omega)
    set a := U.max' ne with ha
    have ma : a ∈ U := U.max'_mem ne
    rw [avoid] at t
    have h := List.all_eq_true.mp t a (List.mem_range.mpr (lt a ma))
    have below : ∀ x ∈ U.erase a, x < a := fun x hx =>
      lt_of_le_of_ne (U.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    rcases ih a h (U.erase a) (by rw [Finset.card_erase_of_mem ma, c]; rfl) below with ⟨S,hS,q⟩|⟨h,hh,q⟩
    · obtain ⟨hS,b⟩ := List.mem_filter.mp hS
      refine .inl ⟨S,hS,fun x hx => ?_⟩
      by_cases e : x = a
      · rw [e]; simpa using b
      · exact q x (Finset.mem_erase.mpr ⟨e,hx⟩)
    · exact .inr ⟨h,hh,join (Finset.insert_erase ma).symm q⟩

/-! ### Every packing belongs to a class -/

def size (A : Active) : ℕ := (Finset.univ.filter fun q : Label => A q = true).card

/-- a packing of 40 tiles in the board, each tile with its own nearest mark (as in case 29) -/
theorem placed_exists {L : ℝ} (hL : L ≤ board) {T : Fin 40 → Sq29.Tile} (P : Packing L T) :
    ∃ A F, Placed L A F ∧ size A = 40 := by
  choose v hv using fun i => first_axis (T i).u
  let G : Fin 40 → Sq29.Tile := fun i => withAxis (T i) (v i)
  have unit : ∀ i, (G i).unit := fun i => (hv i).1.norm (P.1 i).1
  have fits : ∀ i, (G i).fits L := fun i => fits_axis (P.1 i).2 (hv i).1
  have orient : ∀ i, Global.first (G i).u := fun i => (hv i).2
  have apart : ∀ i j, i ≠ j → Apart (G i) (G j) := fun i j ne x h1 h2 =>
    P.2 i j ne x ((inner_axis (P.1 i).1 (hv i).1 x).mp h1) ((inner_axis (P.1 j).1 (hv j).1 x).mp h2)
  choose b hb using fun i => Global.assign (unit i) (fits i) hL
  have inj : Function.Injective b := by
    intro i j e
    by_contra ne
    have a := own_inner (unit i) (hb i).1
    have c := own_inner (unit j) (hb j).1
    rw [← e] at c
    exact apart i j ne _ a c
  classical
  let A : Active := fun q => decide (∃ i, b i = q)
  have hA : ∀ q, A q = true ↔ ∃ i, b i = q := fun q => decide_eq_true_iff
  let c : Label → Fin 40 := fun q => if h : ∃ i, b i = q then h.choose else 0
  have hc : ∀ q, A q = true → b (c q) = q := fun q hq => by
    have h := (hA q).mp hq
    have e : c q = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  refine ⟨A, fun q => G (c q), ⟨fun q _ => unit _, fun q _ => fits _, fun q _ => orient _, fun q hq => ?_, fun p q hp hq ne => ?_⟩, ?_⟩
  · have := hb (c q); rw [hc q hq] at this; exact this
  · exact apart _ _ fun e => ne (by rw [← hc p hp, ← hc q hq, e])
  · unfold size
    have : (Finset.univ.filter fun q : Label => A q = true) = Finset.univ.image b := by
      ext q; simp [hA]
    rw [this, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

/-- the marks without a tile -/
def spare (A : Active) : Finset ℕ := (Finset.univ.filter fun q : Label => A q = false).image Fin.val

theorem spare_card {A : Active} (n : size A = 40) : (spare A).card = 5 := by
  rw [spare, Finset.card_image_of_injective _ Fin.val_injective]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Label)) (fun q => A q = true)
  unfold size at n
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem mem_spare {A : Active} {q : Label} : q.val ∈ spare A ↔ A q = false := by
  simp [spare, Fin.val_inj]

/-- one batch of groups: grid, limit, masks -/
abbrev Batch := ℕ × ℕ × Array ℕ
def Batch.ok (b : Batch) : Bool := closes b.1 b.2.1 b.2.2
def allImages (bs : List Batch) : List ℕ := (bs.flatMap fun b => b.2.2.toList).flatMap images

/-- **The bound for 40 tiles, if the finite checks hold.** -/
theorem lower {bs : List Batch} (ok : ∀ b ∈ bs, b.ok = true) (bx : ∀ h ∈ known, boxes 2 200 #[full ^^^ h] = true)
    (t : avoid known 5 45 (allImages bs) 0 = true)
    {L : ℝ} {T : Fin 40 → Sq29.Tile} (P : Packing L T) : 4+2*√2 ≤ L := by
  rcases le_total L board with hL|hL
  · obtain ⟨A,F,Q,n⟩ := placed_exists hL P
    rcases avoid_sound _ _ _ _ t (spare A) (spare_card n) (fun x hx => by
        obtain ⟨q,-,rfl⟩ := Finset.mem_image.mp hx; exact q.isLt) with ⟨S,hS,q⟩|⟨h,hh,q⟩
    · obtain ⟨m,hm,hS⟩ := List.mem_flatMap.mp hS
      obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hm
      refine (shut_images (shut_of_closes (ok b hb) (Array.mem_toList_iff.mp hm)) S hS L hL A F Q fun i hi => ?_).elim
      by_contra c
      have := q i.val (mem_spare.mpr (by simpa using c))
      rw [enabled, this] at hi
      exact Bool.false_ne_true hi
    · refine boxed hL (bx h hh) (Array.mem_singleton.mpr rfl) (fun i hi => ?_) Q
      by_contra c
      have e := q i.val
      rw [decide_eq_true (mem_spare.mpr (by simpa using c)), Bool.or_true] at e
      rw [enabled, full, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, e] at hi
      simp [i.isLt] at hi
  · refine le_trans ?_ hL
    have := (root_two).2
    unfold board
    linarith only [this]

/-- **The least side for 40 tiles, if the finite checks hold.** -/
theorem least {bs : List Batch} (ok : ∀ b ∈ bs, b.ok = true) (bx : ∀ h ∈ known, boxes 2 200 #[full ^^^ h] = true)
    (t : avoid known 5 45 (allImages bs) 0 = true) :
    IsLeast {L : ℝ | ∃ T : Fin 40 → Sq29.Tile, Packing L T} (4+2*√2) := by
  refine ⟨?_, fun L ⟨T,P⟩ => lower ok bx t P⟩
  obtain ⟨T,P,-⟩ := Gobel.Wide.forty.1
  exact ⟨T,P⟩

end Sq29.Forty
