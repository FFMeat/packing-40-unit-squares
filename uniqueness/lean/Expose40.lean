import Finish
import Frames40

/-! Adapted from the pinned BoxSound.boxed, Finish.placed_exists and Finish.lower.
Keep the actual input indices through a fresh assignment for each view. -/
noncomputable section
namespace Sq29.Forty
section
open Discrete Gobel

theorem keep_centres {L : ℝ} (hL : L ≤ Global.board) {k limit : Nat} {ms : Array Nat}
    (h : boxes k limit ms = true) {m : Nat} (hm : m ∈ ms) {A : Active} {F : Label → Sq29.Tile}
    (sub : ∀ i, enabled m i = true → A i = true) (P : Global.Placed L A F) :
    ∀ i ∈ Wide.slots, ∃ j, A j = true ∧ Box (F j).z (ref i).z (1/20) := by
  unfold boxes at h
  simp only [Bool.and_eq_true] at h
  have ready : Ready (grid k) := ⟨grid_nonzero k,h.1⟩
  obtain ⟨p,hp,hz,-⟩ := (P.subset sub).realize (grid_good k) hL
  have c := boxSearch_sound ready hp (board_start ready hp)
    (Array.all_eq_true_iff_forall_mem.mp h.2 m hm)
  intro i hi
  obtain ⟨q,hq,e,f⟩ := slot_center i hi
  obtain ⟨j,hj,b⟩ := c q hq
  rw [hz] at b
  exact ⟨j,sub j hj,close_box (z := (F j).z) (w := (F j).u) b e f⟩

end
open Global hiding Z2 Label
open Discrete (Label Active enabled)

theorem retain_indices {L : ℝ} (hL : L ≤ board) {T : Fin 40 → Sq29.Tile} (P : Packing L T) :
    ∃ A F, Placed L A F ∧ size A = 40 ∧ (∀ q, ∃ i, (F q).z = (T i).z) := by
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
  refine ⟨A, fun q => G (c q), ⟨fun q _ => unit _, fun q _ => fits _, fun q _ => orient _, fun q hq => ?_, fun p q hp hq ne => ?_⟩, ?_, fun q => ⟨c q,rfl⟩⟩
  · have := hb (c q); rw [hc q hq] at this; exact this
  · exact apart _ _ fun e => ne (by rw [← hc p hp, ← hc q hq, e])
  · unfold size
    have : (Finset.univ.filter fun q : Label => A q = true) = Finset.univ.image b := by
      ext q; simp [hA]
    rw [this, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

theorem supply_if {bs : List Batch} (ok : ∀ b ∈ bs, b.ok = true) (bx : ∀ h ∈ known, boxes 2 200 #[full ^^^ h] = true)
    (t : avoid known 5 45 (allImages bs) 0 = true)
    : Gobel.Equality.Supply := by
  intro T P
  have hL : Gobel.answer ≤ board := by
    unfold board Gobel.answer
    linarith only [root_two.2]
  let L := Gobel.answer
  obtain ⟨A,F,Q,n,w⟩ := retain_indices hL P
  rcases avoid_sound _ _ _ _ t (spare A) (spare_card n) (fun x hx => by
      obtain ⟨q,-,rfl⟩ := Finset.mem_image.mp hx; exact q.isLt) with ⟨S,hS,q⟩|⟨h,hh,q⟩
  · obtain ⟨m,hm,hS⟩ := List.mem_flatMap.mp hS
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hm
    refine (shut_images (shut_of_closes (ok b hb) (Array.mem_toList_iff.mp hm)) S hS L hL A F Q fun i hi => ?_).elim
    by_contra c
    have := q i.val (mem_spare.mpr (by simpa using c))
    rw [enabled, this] at hi
    exact Bool.false_ne_true hi
  · have sub : ∀ i, enabled (full ^^^ h) i = true → A i = true := by
      intro i hi
      by_contra c
      have e := q i.val
      rw [decide_eq_true (mem_spare.mpr (by simpa using c)), Bool.or_true] at e
      rw [enabled, full, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, e] at hi
      simp [i.isLt] at hi
    intro i hi
    obtain ⟨j,_,a⟩ := keep_centres hL (bx h hh) (Array.mem_singleton.mpr rfl) sub Q i hi
    obtain ⟨k,e⟩ := w j
    exact ⟨k,by rwa [← e]⟩

end Sq29.Forty
#print axioms Sq29.Forty.keep_centres
#print axioms Sq29.Forty.retain_indices
#print axioms Sq29.Forty.supply_if
