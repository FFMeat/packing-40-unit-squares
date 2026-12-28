import Line40
import Unlabelled

/-! Lift the original windows to arbitrary quarter-turn views. Everything up to
the last application is conditional on a single statement about the centres. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide

abbrev Board := Fin 40 → Tile
def Supply : Prop := ∀ F : Board, Packing answer F → Covers F
def xy (z : V) := z.1 + answer/2
def yy (z : V) := z.2 + answer/2
def uu (z : V) := dot diag z
def vv (z : V) := dot (J diag) z
def turn (F : Board) : Board := cwT ∘ F
def flip (F : Board) : Board := swT ∘ F

variable {F : Board} {z w : V} {k : Fin 40} {i : Idx}

@[simp] theorem xy_cw (z : V) : xy (cw z) = yy z := rfl
@[simp] theorem yy_cw (z : V) : yy (cw z) = answer - xy z := by simp [xy,yy,cw]; ring
@[simp] theorem uu_cw (z : V) : uu (cw z) = vv z := cw_along _
@[simp] theorem vv_cw (z : V) : vv (cw z) = -uu z := by simp [uu,vv,dot,J,cw]
@[simp] theorem xy_sw (z : V) : xy (sw z) = yy z := rfl
@[simp] theorem yy_sw (z : V) : yy (sw z) = xy z := rfl
@[simp] theorem uu_sw (z : V) : uu (sw z) = uu z := by simp [uu,dot,sw,diag,add_comm]
@[simp] theorem vv_sw (z : V) : vv (sw z) = -vv z := by simp [vv,dot,J,sw,diag]
@[simp] theorem turned (F : Board) (i : Fin 40) : (turn F i).z = cw (F i).z := rfl
@[simp] theorem flipped (F : Board) (i : Fin 40) : (flip F i).z = sw (F i).z := rfl
@[simp] theorem xy_loc (x y : ℝ) : xy (loc x y) = x := by simp [xy,loc]
@[simp] theorem yy_loc (x y : ℝ) : yy (loc x y) = y := by simp [yy,loc]
@[simp] theorem uu_pt (s t : ℝ) : uu (pt s t) = s := along _ _
@[simp] theorem vv_pt (s t : ℝ) : vv (pt s t) = t := across_pt _ _
theorem back_xy (z : V) : loc (xy z) (yy z) = z := by simp [xy,yy,loc]
theorem back_uv (z : V) : pt (uu z) (vv z) = z := decomp dsq z
theorem sum_uv (z : V) : xy z + yy z = answer + Real.sqrt 2 * uu z := by
  rw [← back_uv z,uu_pt]
  simp [pt,diag,J,xy,yy]; ring
theorem sub_uv (z : V) : yy z - xy z = Real.sqrt 2 * vv z := by
  rw [← back_uv z,vv_pt]
  simp [pt,diag,J,xy,yy]; ring

theorem turn_pack (p : Packing answer F) : Packing answer (turn F) :=
  ⟨fun j => ⟨(p.1 j).1,cw_fits (p.1 j).2⟩,fun _ _ d => cw_apart (p.2 _ _ d)⟩

theorem flip_pack (p : Packing answer F) : Packing answer (flip F) := by
  refine ⟨fun j => ⟨?_,sw_fits (p.1 j).2⟩,fun _ _ d => sw_apart (p.2 _ _ d)⟩
  simpa [flip,swT,Tile.unit,dot] using (p.1 j).1

def border : Idx → Bool
  | .inl (_,k) => k != 4
  | .inr (m,n) => m == 0 || m == 3 || n == 0 || n == 3

abbrev Window (z : V) (i : Idx) : Prop := Box z (ref i).z (1/20)
def Free (z : V) := ∀ i, border i → ¬ Window z i

theorem slot_border : ∀ i : Idx, i ∈ slots → border i := by decide +kernel
theorem spin_border : ∀ i : Idx, border (spin i) = border i := by decide +kernel

theorem cw_ref (i : Idx) : cw (ref (spin i)).z = (ref i).z :=
  congrArg Tile.z (spin_ref i)

theorem window_cw : Window (cw z) i ↔ Window z (spin i) := by
  unfold Window
  rw [← cw_ref i]
  simp only [Box,cw,neg_sub_neg,abs_sub_comm (ref (spin i)).z.1 z.1,and_comm]

theorem Free.turn (f : Free z) : Free (cw z) := by
  intro i b a
  exact f _ ((spin_border i).trans b) (window_cw.mp a)

def switch (k : K) : K :=
  match k.val with
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 4 | _ => 2

def reflect : Idx → Idx
  | .inl (r,k) => corner (0-r) (switch k)
  | .inr (m,n) => mid m (3-n)

theorem reflect_border : ∀ i : Idx, border (reflect i) = border i := by decide +kernel

theorem sw_ref (i : Idx) : sw (ref i).z = (ref (reflect i)).z := by
  rcases i with ⟨r,k⟩|⟨m,n⟩
  · change sw (quarter r (step k)) = quarter (0-r) (step (switch k))
    have h : step (switch k) = sw (step k) := by fin_cases k <;> rfl
    rw [h]
    generalize step k = z
    fin_cases r
    · rfl
    · change sw (J z) = -J (sw z)
      ext <;> simp [sw,J]
    · rfl
    · change sw (-J z) = J (sw z)
      ext <;> simp [sw,J]
  · change sw (pt (h m) (h n)) = pt (h m) (h (3-n))
    rw [h_inv]
    ext <;> simp [sw,pt,diag,J]

theorem Free.flip (f : Free z) : Free (sw z) := by
  intro i b a
  apply f (reflect i) ((reflect_border i).trans b)
  unfold Window
  rw [← sw_ref i]
  exact ⟨a.2,a.1⟩

theorem Free.other (f : Free (F k).z) {j : Fin 40} (s : i ∈ slots)
    (a : Window (F j).z i) : k ≠ j := by
  rintro rfl
  exact f i (slot_border _ s) a

end Gobel.Equality
#print axioms Gobel.Equality.Free.turn
#print axioms Gobel.Equality.Free.flip
