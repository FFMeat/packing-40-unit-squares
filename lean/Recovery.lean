import Partners
import Precision

noncomputable section
namespace Gobel
open Sq29

variable {u v w n : V} {A : Tile} {P : Plan} {L : ℝ}

theorem axis_sign (h : Axis u w) : Axis u (-w) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [Axis]

theorem axis_quarter (h : Axis u w) : Axis u (J w) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [Axis]

theorem align_axes (h : Axis u w) (k : Axis n v)
    (g : 1 ≤ dot w v + 2*tol*mass w) : ∃ z, Axis u z ∧ 1 ≤ dot z n + 2*tol*mass z := by
  rcases k with rfl|rfl|rfl|rfl
  · exact ⟨w,h,g⟩
  · refine ⟨-w,axis_sign h,?_⟩
    simpa [mass] using g
  · refine ⟨-J w,axis_sign (axis_quarter h),?_⟩
    rw [neg_dot,dot_J,neg_neg]
    simpa [mass,J,add_comm] using g
  · refine ⟨J w,axis_quarter h,?_⟩
    rw [dot_neg] at g
    rw [dot_J]
    simpa [mass,J,add_comm] using g

def Marked (P : Plan) := ∀ i, Box (P i).z (ref i).z tol

theorem restore_angle (a : Packing L P) (m : Marked P) (i : Idx) :
    ∃ v, Axis (P i).u v ∧ Close v (ref i).u := by
  obtain ⟨j,z,h⟩ := partner i
  have q := h.norm (scene i)
  have k : Box ((P j).z-(P i).z) ((ref j).z-(ref i).z) (2*tol) := by
    obtain ⟨b,c⟩ := m i
    obtain ⟨d,e⟩ := m j
    simp only [Box,Prod.fst_sub,Prod.snd_sub,abs_le] at b c d e ⊢
    constructor <;> constructor <;> linarith only [b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]
  obtain ⟨w,t,e⟩ := find_axis (a.1 i).1 (a.1 j).1 (a.2 i j z) q k
  obtain ⟨v,b,g⟩ := align_axes t h e
  refine ⟨v,b,?_⟩
  have r := b.norm (a.1 i).1
  rcases i with ⟨c,f⟩ | ⟨s,d⟩
  · exact close_first r g
  · exact close_slant r g

theorem same_box (h : A.unit) (a : Axis A.u n) (x : V) :
    (Tile.mk A.z n).closed x ↔ A.closed x := by
  rw [closed_proj (a:=⟨A.z,n⟩) (a.norm h), closed_proj h]
  rcases a with rfl|rfl|rfl|rfl <;>
    simp only [J_neg,J_J,neg_neg,neg_dot,abs_neg,and_comm]

theorem same_open (h : A.unit) (a : Axis A.u n) (x : V) :
    (Tile.mk A.z n).inner x ↔ A.inner x := by
  rw [inner_proj (a:=⟨A.z,n⟩) (a.norm h), inner_proj h]
  rcases a with rfl|rfl|rfl|rfl <;>
    simp only [J_neg,J_J,neg_neg,neg_dot,abs_neg,and_comm]

def reset (P : Plan) (f : Idx → V) : Plan := fun i => ⟨(P i).z,f i⟩

theorem reset_pack (p : Packing L P) {f : Idx → V} (h : ∀ i, Axis (P i).u (f i)) :
    Packing L (reset P f) :=
  ⟨fun i => ⟨(h i).norm (p.1 i).1,fun x g =>
    (p.1 i).2 x ((same_box (p.1 i).1 (h i) x).mp g)⟩,
   fun i j k x g r => p.2 i j k x ((same_open (p.1 i).1 (h i) x).mp g)
     ((same_open (p.1 j).1 (h j) x).mp r)⟩

theorem recovery (p : Packing L P) (m : Marked P) :
    ∃ f, (∀ i, Axis (P i).u (f i)) ∧ Packing L (reset P f) ∧ Nearby (reset P f) := by
  choose f g r using restore_angle p m
  refine ⟨f,g,reset_pack p g,fun i => ⟨?_,r i⟩⟩
  have k : tol ≤ 1/100 := by norm_num [tol]
  exact ⟨(m i).1.trans k,(m i).2.trans k⟩

theorem fixed_angles (p : Packing L P) (m : Marked P) (l : L ≤ answer) :
    L = answer ∧ ∀ i, (P i).z = (ref i).z ∧ Axis (P i).u (ref i).u ∧
      ∀ x, (P i).closed x ↔ (ref i).closed x := by
  obtain ⟨f,g,r,n⟩ := recovery p m
  obtain ⟨s,e⟩ := local_rigid r n l
  refine ⟨s,fun i => ?_⟩
  rw [← e]
  exact ⟨rfl,g i,fun x => (same_box (p.1 i).1 (g i) x).symm⟩

end Gobel
