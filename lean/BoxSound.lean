import BoxSearch
import Settled
import WideResult

/-! If every leaf of the second search is empty or has the ten boxes, the side is at least `4+2√2`. -/
namespace Sq29.Forty
open Discrete

variable {g : Grid} {A : Active} {p : Label → Pose} {s : Board}

theorem captured_sound (hs : RealBoard A p s) (h : captured s A = true) :
    ∀ q ∈ ten, ∃ i, A i = true ∧ (around q near).Has (p i).z := by
  intro q hq
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h q hq)
  have a : A i = true := (List.mem_filter.mp hi).2
  obtain ⟨z,hz,hv⟩ := (hs _ a).witness
  exact ⟨i,a,box_supported hv.cover.support (List.all_eq_true.mp (List.all_eq_true.mp h z hz))⟩

theorem boxSearch_sound {plan : Schedule} {js : List Label} {budget depth : ℕ}
    (hg : Ready g) (hp : Realized g marks A p) (hs : RealBoard A p s)
    (h : (boxSearch (table (source g)) A plan js s budget depth).isSome = true) :
    ∀ q ∈ ten, ∃ i, A i = true ∧ (around q near).Has (p i).z := by
  induction depth generalizing s budget with
  | zero => simp [boxSearch] at h
  | succ depth ih =>
    rw [boxSearch] at h
    split at h
    · contradiction
    rw [ite_eq_right (occupied hs js)] at h
    have hv := propagation hg.lined hp js hs plan.rounds
    cases he : propagate (table (source g)) A js s plan.rounds with
    | none =>
      rw [he] at hv
      exact False.elim hv
    | some u =>
      rw [he] at hv h
      change RealBoard A p u at hv
      dsimp only at h
      split at h
      · rename_i hdone
        exact captured_sound hv hdone
      split at h
      · contradiction
      let z := (aim u A).getD (suggest plan.method u js)
      cases hleft : boxSearch (table (source g)) A plan js (child u z.i z.h) (budget-1) depth with
      | none =>
        rw [hleft] at h
        contradiction
      | some remain =>
        rw [hleft] at h
        rcases alternatives z.h (p z.i).z with h₁|h₂
        · exact ih (board_child hv z.i z.h h₁) (budget := budget-1) (by simp [hleft])
        · exact ih (board_child hv z.i _ h₂) (budget := remain) h

noncomputable section
open Gobel

/-- the centre of a tile near a rounded centre `q` is near the exact centre `w` -/
theorem close_box {z w : V} {q : Discrete.Z2} (h : (around q near).Has (Global.center ⟨z,w⟩))
    {v : V} (e : |(q.1:ℝ)-4000000*v.1| ≤ 4) (f : |(q.2:ℝ)-4000000*v.2| ≤ 4) : Box z v (1/20) := by
  obtain ⟨a,b,c,d⟩ := h
  simp only [around, near, Global.center, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_sub, Int.cast_add] at a b c d
  norm_num at a b c d
  rw [abs_le] at e f
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a,b,c,d,e.1,e.2,f.1,f.2]

theorem root_two : (14142135/10000000:ℝ) ≤ √2 ∧ √2 ≤ 14142136/10000000 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

/-- each slot of the theorem has its rounded centre in the list -/
theorem slot_center : ∀ i ∈ Wide.slots, ∃ q ∈ ten,
    |(q.1:ℝ)-4000000*(ref i).z.1| ≤ 4 ∧ |(q.2:ℝ)-4000000*(ref i).z.2| ≤ 4 := by
  obtain ⟨a,b⟩ := root_two
  have two : √2*√2 = 2 := Real.mul_self_sqrt (by norm_num)
  intro i hi
  simp only [Wide.slots, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨(-11656854,-11656854),by decide,?_,?_⟩ <;> norm_num [ref,quarter,step,loc,answer,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(-7656854,-11656854),by decide,?_,?_⟩ <;> norm_num [ref,quarter,step,loc,answer,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(-3656854,-11656854),by decide,?_,?_⟩ <;> norm_num [ref,quarter,step,loc,answer,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(0,-8485281),by decide,by norm_num [ref,pt,diag,J,Gobel.h,abs_le],?_⟩
    norm_num [ref,pt,diag,J,Gobel.h,abs_le]
    constructor <;> linarith only [a,b]
  · refine ⟨(2828427,-5656854),by decide,?_,?_⟩ <;> norm_num [ref,pt,diag,J,Gobel.h,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(5656854,-2828427),by decide,?_,?_⟩ <;> norm_num [ref,pt,diag,J,Gobel.h,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(8485281,0),by decide,?_,by norm_num [ref,pt,diag,J,Gobel.h,abs_le]⟩
    norm_num [ref,pt,diag,J,Gobel.h,abs_le]
    constructor <;> linarith only [a,b]
  · refine ⟨(11656854,3656854),by decide,?_,?_⟩ <;> norm_num [ref,quarter,step,loc,answer,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(11656854,7656854),by decide,?_,?_⟩ <;> norm_num [ref,quarter,step,loc,answer,abs_le] <;> constructor <;> linarith only [a,b]
  · refine ⟨(11656854,11656854),by decide,?_,?_⟩ <;> norm_num [ref,quarter,step,loc,answer,abs_le] <;> constructor <;> linarith only [a,b]

/-- **the leaf with the known packing** -/
theorem boxed {L : ℝ} (hL : L ≤ Global.board) {k limit : Nat} {ms : Array Nat}
    (h : boxes k limit ms = true) {m : Nat} (hm : m ∈ ms) {A : Active} {F : Label → Sq29.Tile}
    (sub : ∀ i, enabled m i = true → A i = true) (P : Global.Placed L A F) : 4+2*√2 ≤ L := by
  unfold boxes at h
  simp only [Bool.and_eq_true] at h
  have ready : Ready (grid k) := ⟨grid_nonzero k,h.1⟩
  obtain ⟨p,hp,hz,-⟩ := (P.subset sub).realize (grid_good k) hL
  have c := boxSearch_sound ready hp (board_start ready hp)
    (Array.all_eq_true_iff_forall_mem.mp h.2 m hm)
  let G : {i // A i = true} → Sq29.Tile := fun i => F i.val
  have pack : Packing L G := ⟨fun i => ⟨P.unit _ i.2,P.fits _ i.2⟩,
    fun i j ne => P.apart _ _ i.2 j.2 (Subtype.val_injective.ne ne)⟩
  refine Wide.ten_bound pack fun i hi => ?_
  obtain ⟨q,hq,e,f⟩ := slot_center i hi
  obtain ⟨j,hj,b⟩ := c q hq
  rw [hz] at b
  exact ⟨⟨j,sub j hj⟩,close_box (z := (F j).z) (w := (F j).u) b e f⟩

end
end Sq29.Forty

#print axioms Sq29.Forty.boxed
