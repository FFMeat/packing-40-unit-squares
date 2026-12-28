import RivalFaces

/-! For two freely rotated unit squares the exact minimum distance between
centres at fixed relative orientation is the half-sum of the two widths
in one tile's own coordinates. The slack controls the whole displacement.
This file uses no reference packing or board. -/
noncomputable section
namespace Touch
open Sq29
variable {u v w n : V} {A B : Tile}

/-- In terms of the relative angle this is (1 + |cos| + |sin|) / 2. -/
def cost (u v : V) := 1/2 + width u v

theorem cost_ge (a : dot u u = 1) (b : dot v v = 1) : 1 ≤ cost u v := by
  unfold cost
  linarith only [Rival29.at_least a b]

theorem norm0 (h : dot v v ≤ 0) : v = 0 := by
  unfold dot at h
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
    nlinarith only [h,sq_nonneg v.1,sq_nonneg v.2]

theorem nearest (a : A.unit) (b : B.unit) (e : Apart A B) :
    ∃ n, (Axis A.u n ∨ Axis B.u n) ∧
      dot (B.z-A.z-cost A.u B.u • n) (B.z-A.z-cost A.u B.u • n) +
        (cost A.u B.u)^2 ≤ dot (B.z-A.z) (B.z-A.z) := by
  obtain ⟨n,z,s⟩ := axis_separation a b e
  have q := z.elim (fun i => i.norm a) (fun j => j.norm b)
  have h : cost A.u B.u ≤ dot n (B.z-A.z) := by
    unfold cost
    rcases z with w|w
    · rwa [Separates,Rival29.own a w,Rival29.width_axis _ w,Rival29.reciprocal] at s
    · rwa [Separates,Rival29.own b w,Rival29.width_axis _ w,add_comm] at s
  refine ⟨n,z,?_⟩
  generalize B.z - A.z = y at h ⊢
  have t := mul_le_mul_of_nonneg_left h ((show (0:ℝ) ≤ 1 by norm_num).trans (cost_ge a b))
  simp only [dot_sub,sub_dot,smul_dot,dot_smul,q,dot_comm y n]
  linarith only [t]

theorem minimum (a : A.unit) (b : B.unit) (e : Apart A B) :
    (cost A.u B.u)^2 ≤ dot (B.z-A.z) (B.z-A.z) := by
  obtain ⟨n,_,w⟩ := nearest a b e
  generalize B.z-A.z-cost A.u B.u • n = y at w
  exact (le_add_of_nonneg_left (show 0 ≤ dot y y from
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).trans w

theorem attainable (a : A.unit) (b : dot v v = 1) :
    ∃ B : Tile, B.u = v ∧ B.unit ∧ Apart A B ∧
      dot (B.z-A.z) (B.z-A.z) = (cost A.u v)^2 := by
  let B : Tile := ⟨A.z + cost A.u v • A.u,v⟩
  have m : Axis A.u A.u := Or.inl rfl
  have p : B.z - A.z = cost A.u v • A.u := add_sub_cancel_left _ _
  refine ⟨B,rfl,b,apart_of_axis a (show B.unit from b) (m.ne a) ?_,?_⟩
  · rw [Rival29.own a m,← neg_sub B.z,p,dot_neg,abs_neg,dot_smul,
        show dot A.u A.u = 1 from a,mul_one]
    change 1/2 + width v A.u ≤ |cost A.u v|
    rw [Rival29.reciprocal]
    exact le_abs_self _
  · rw [p,smul_dot,dot_smul,show dot A.u A.u = 1 from a]
    ring

theorem width_min (a : dot u u = 1) (h : dot v v = 1) (e : width u v ≤ 1/2) :
    Axis u v := by
  have t : |dot u v| + |dot (J u) v| = 1 := by
    have g := Rival29.at_least a h
    rw [width,dot_comm v u,dot_comm v (J u)] at g e
    linarith
  have p : |dot u v| * |dot (J u) v| = 0 := by
    have q := congrArg (fun x : ℝ => x^2) t
    rw [add_sq,sq_abs,sq_abs] at q
    linarith only [q,dot_expand a v v,h]
  have f := decomp a v
  rcases mul_eq_zero.mp p with j|j
  · have m := abs_eq_zero.mp j
    rw [j,zero_add,abs_eq (by norm_num)] at t
    rcases t with w|w <;> rw [m,w] at f <;> simp at f <;> simp [Axis,← f]
  · have m := abs_eq_zero.mp j
    rw [j,add_zero,abs_eq (by norm_num)] at t
    rcases t with w|w <;> rw [m,w] at f <;> simp at f <;> simp [Axis,← f]

theorem unit_contact (a : A.unit) (b : B.unit) (e : Apart A B)
    (one : dot (B.z-A.z) (B.z-A.z) = 1) :
    Axis A.u (B.z-A.z) ∧ Axis B.u (B.z-A.z) := by
  obtain ⟨n,g,f⟩ := axis_separation a b e
  have k := g.elim (fun i => i.norm a) (fun j => j.norm b)
  have l := Rival29.at_least a k
  have r := Rival29.at_least b k
  unfold Separates at f
  have w : dot n (B.z-A.z) ≤ 1 := by
    nlinarith only [dot_expand k (B.z-A.z) (B.z-A.z),one,sq_nonneg (dot (J n) (B.z-A.z))]
  have t : B.z-A.z = n := by
    apply sub_eq_zero.mp
    apply norm0
    generalize B.z - A.z = x at f one ⊢
    rw [sub_dot,dot_sub,dot_sub,k,one,dot_comm x n]
    linarith only [l,r,f]
  rw [t]
  exact ⟨width_min a k (by linarith only [r,f,w]),width_min b k (by linarith only [l,f,w])⟩

theorem common_axis (a : Axis u n) (b : Axis v n) : Axis u v := by
  rcases b with rfl|rfl|rfl|rfl
  · exact a
  · rcases a with h|h|h|h <;> apply_fun Neg.neg at h <;> simp at h <;> simp [Axis,h]
  · rcases a with h|h|h|h <;> apply_fun (fun z => -J z) at h <;> simp at h <;> simp [Axis,h]
  · rcases a with h|h|h|h <;> apply_fun J at h <;> simp at h <;> simp [Axis,h]

/-- A reference with no isolated vertices in its unit-distance graph is
determined by its centres, without a wall or an angle assumption. -/
theorem by_centres {ι : Type} {F G : ι → Tile} {L : ℝ}
    (p : Packing L F) (a : ∀ i, (G i).unit)
    (c : ∀ i, (F i).z = (G i).z)
    (partner : ∀ i, ∃ j, i ≠ j ∧ Axis (G i).u ((G j).z-(G i).z)) (i : ι) :
    Axis (F i).u (G i).u ∧ ∀ x, (F i).closed x ↔ (G i).closed x := by
  obtain ⟨j,n,r⟩ := partner i
  rw [← c j,← c i] at r
  have h := common_axis (unit_contact (p.1 i).1 (p.1 j).1 (p.2 _ _ n) (r.norm (a i))).1 r
  refine ⟨h,fun x => ?_⟩
  rw [closed_proj (p.1 i).1,closed_proj (a i),c i]
  rcases h with h|h|h|h <;> rw [h] <;> simp only [J_neg,J_J,neg_neg,neg_dot,abs_neg,and_comm]

end Touch
#print axioms Touch.by_centres
#print axioms Touch.nearest
#print axioms Touch.minimum
#print axioms Touch.attainable
#print axioms Touch.unit_contact
