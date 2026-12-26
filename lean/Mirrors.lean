import Sets
import Settled

/-! The images of a packing under the reflection of the first axis and under the half turn.
The reflection is that of case 29 (`Close.lean`). -/
noncomputable section
namespace Sq29.Forty
open Global hiding Z2 Label
open Discrete (Label Active enabled)

def mirror (i : Label) : Label := ⟨mirList.getD i.val 0 % 45, Nat.mod_lt _ (by decide)⟩
def back (i : Label) : Label := ⟨rotList.getD i.val 0 % 45, Nat.mod_lt _ (by decide)⟩
theorem mirror_twice : ∀ q, mirror (mirror q) = q := by decide +kernel
theorem back_twice : ∀ q, back (back q) = q := by decide +kernel
theorem mirror_point : ∀ q, point (mirror q) = (-(point q).1, (point q).2) := by decide +kernel
theorem back_point : ∀ q, point (back q) = (-(point q).1, -(point q).2) := by decide +kernel
theorem mirPairs_eq : mirPairs = (List.finRange 45).map fun q => (q.val,(mirror q).val) := by decide +kernel
theorem rotPairs_eq : rotPairs = (List.finRange 45).map fun q => (q.val,(back q).val) := by decide +kernel

def flipV (p : V) : V := (-p.1, p.2)
def flip (a : Sq29.Tile) : Sq29.Tile := ⟨flipV a.z, (a.u.2, a.u.1)⟩
def half (a : Sq29.Tile) : Sq29.Tile := ⟨-a.z, a.u⟩

theorem flip_unit {a : Sq29.Tile} (h : a.unit) : (flip a).unit := by
  unfold Sq29.Tile.unit at *
  simp only [flip, dot] at *
  linarith

theorem flip_proj (a : Sq29.Tile) (p : V) :
    dot (flip a).u (p - (flip a).z) = dot (J a.u) (flipV p - a.z) ∧ dot (J (flip a).u) (p - (flip a).z) = dot a.u (flipV p - a.z) := by
  constructor <;> simp only [flip, flipV, dot, J, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem flip_inner {a : Sq29.Tile} (h : a.unit) (p : V) : (flip a).inner p ↔ a.inner (flipV p) := by
  rw [inner_proj (flip_unit h), inner_proj h, (flip_proj a p).1, (flip_proj a p).2]; exact and_comm
theorem flip_closed {a : Sq29.Tile} (h : a.unit) (p : V) : (flip a).closed p ↔ a.closed (flipV p) := by
  rw [closed_proj (flip_unit h), closed_proj h, (flip_proj a p).1, (flip_proj a p).2]; exact and_comm

theorem half_proj (a : Sq29.Tile) (v p : V) : |dot v (p - (half a).z)| = |dot v (-p - a.z)| := by
  have e : dot v (-p - a.z) = -dot v (p - (half a).z) := by simp only [half, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  rw [e, abs_neg]
theorem half_inner {a : Sq29.Tile} (h : a.unit) (p : V) : (half a).inner p ↔ a.inner (-p) := by
  rw [inner_proj (a := half a) h, inner_proj h, half_proj, half_proj]; rfl
theorem half_closed {a : Sq29.Tile} (h : a.unit) (p : V) : (half a).closed p ↔ a.closed (-p) := by
  rw [closed_proj (a := half a) h, closed_proj h, half_proj, half_proj]; rfl

theorem flip_score (a : Sq29.Tile) (q : Label) : score (flip a) (mirror q) = score a q := by
  have e : center (flip a) - vec (point (mirror q)) = flipV (center a - vec (point q)) := by
    rw [mirror_point]
    ext
    · simp [center, flip, flipV, vec]; ring
    · simp [center, flip, flipV, vec]
  have s1 (x : V) : dot (flip a).u (flipV x) = dot (J a.u) x := by simp only [flip, flipV, dot, J]; ring
  have s2 (x : V) : dot (J (flip a).u) (flipV x) = dot a.u x := by simp only [flip, flipV, dot, J]; ring
  unfold score boxNorm
  rw [e, s1, s2, max_comm]

theorem half_score (a : Sq29.Tile) (q : Label) : score (half a) (back q) = score a q := by
  have e : center (half a) - vec (point (back q)) = -(center a - vec (point q)) := by
    rw [back_point]
    ext <;> simp [center, half, vec] <;> ring
  unfold score boxNorm
  rw [e, dot_neg, dot_neg, abs_neg, abs_neg]; rfl

variable {L : ℝ} {A : Active} {F : Label → Sq29.Tile}

theorem placed_flip (P : Placed L A F) : Placed L (fun q => A (mirror q)) (fun q => flip (F (mirror q))) := by
  refine ⟨fun q h => flip_unit (P.unit _ h), fun q h p hp => ?_, fun q h => ⟨(P.orient _ h).2,(P.orient _ h).1⟩, fun q h => ?_, fun p q hp hq ne x h1 h2 => ?_⟩
  · have := P.fits _ h _ ((flip_closed (P.unit _ h) p).mp hp)
    simpa [flipV] using this
  · have o := P.owns _ h
    have e : ∀ j, score (flip (F (mirror q))) j = score (F (mirror q)) (mirror j) := fun j => by
      have := flip_score (F (mirror q)) (mirror j)
      rwa [mirror_twice] at this
    refine ⟨by rw [e]; exact o.1, fun j => ?_⟩
    rw [e, e]; exact o.2 _
  · refine P.apart _ _ hp hq (fun h => ne ?_) _ ((flip_inner (P.unit _ hp) x).mp h1) ((flip_inner (P.unit _ hq) x).mp h2)
    rw [← mirror_twice p, h, mirror_twice]

theorem placed_half (P : Placed L A F) : Placed L (fun q => A (back q)) (fun q => half (F (back q))) := by
  refine ⟨fun q h => P.unit _ h, fun q h p hp => ?_, fun q h => P.orient _ h, fun q h => ?_, fun p q hp hq ne x h1 h2 => ?_⟩
  · have := P.fits _ h _ ((half_closed (P.unit _ h) p).mp hp)
    simpa using this
  · have o := P.owns _ h
    have e : ∀ j, score (half (F (back q))) j = score (F (back q)) (back j) := fun j => by
      have := half_score (F (back q)) (back j)
      rwa [back_twice] at this
    refine ⟨by rw [e]; exact o.1, fun j => ?_⟩
    rw [e, e]; exact o.2 _
  · refine P.apart _ _ hp hq (fun h => ne ?_) _ ((half_inner (P.unit _ hp) x).mp h1) ((half_inner (P.unit _ hq) x).mp h2)
    rw [← back_twice p, h, back_twice]

/-- no packing of side at most `board` owns all marks of the group `m` -/
def Shut (m : ℕ) : Prop := ∀ (L : ℝ), L ≤ board → ∀ (A : Active) (F : Label → Sq29.Tile),
  Placed L A F → (∀ i, enabled m i = true → A i = true) → False

theorem shut_of_closes {k limit : ℕ} {ms : Array ℕ} (h : closes k limit ms = true) {m : ℕ} (hm : m ∈ ms) : Shut m :=
  fun _ hL _ _ P sub => settled hL h hm sub P

theorem isImage_iff {f : Label → Label} {l : List (ℕ × ℕ)} (e : l = (List.finRange 45).map fun q => (q.val,(f q).val))
    {h k : ℕ} (t : isImage l h k = true) (q : Label) : enabled k q = enabled h (f q) := by
  subst e
  rw [isImage, List.all_map] at t
  exact beq_iff_eq.mp (List.all_eq_true.mp t q (List.mem_finRange q))

theorem shut_mirror {m : ℕ} (s : Shut m) : Shut (image mirPairs m) := by
  unfold image
  dsimp only
  split
  · rename_i t
    refine fun L hL A F P sub => s L hL _ _ (placed_flip P) fun i hi => sub _ ?_
    rw [isImage_iff mirPairs_eq t, mirror_twice]; exact hi
  · exact s

theorem shut_back {m : ℕ} (s : Shut m) : Shut (image rotPairs m) := by
  unfold image
  dsimp only
  split
  · rename_i t
    refine fun L hL A F P sub => s L hL _ _ (placed_half P) fun i hi => sub _ ?_
    rw [isImage_iff rotPairs_eq t, back_twice]; exact hi
  · exact s

theorem shut_images {m : ℕ} (s : Shut m) : ∀ k ∈ images m, Shut k := by
  intro k hk
  simp only [images, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact s
  · exact shut_back s
  · exact shut_mirror s
  · exact shut_mirror (shut_back s)

end Sq29.Forty
