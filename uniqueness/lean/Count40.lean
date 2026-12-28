import Zones40

/-! Count without volume. Every centre can be assigned to at least one slot
of diameter less than one. Ties are harmless, since every choice is bijective. -/
noncomputable section
namespace Gobel.Equality
open Sq29
variable {F : Board} {k j : Fin 40} {z w : V}

def fromCorner (r : I) (z : V) : V :=
  match r.val with
  | 0 => z
  | 1 => cw z
  | 2 => cw (cw z)
  | _ => cw (cw (cw z))

def Side (i : I) (x : ℝ) := if i = 1 then x ≤ 0 else 0 ≤ x

def remaining : Idx → V → Prop
  | .inl (r,_) => fun z => Outer (fromCorner r z)
  | .inr (i,j) => fun z => Inner z ∧ Side i (uu z) ∧ Side j (vv z)

def Claim (i : Idx) (z : V) :=
  if border i then Window z i else Free z ∧ remaining i z

theorem slot_exists (s : Supply) (p : Packing answer F) (j : Fin 40) :
    ∃ i, Claim i (F j).z := by
  by_cases f : Free (F j).z
  · rcases classify s p f with d|d|d|d|d
    · have pick (x : ℝ) : ∃ i : I, i ≠ 0 ∧ i ≠ 3 ∧ Side i x := by
        rcases le_total x 0 with h|h
        · exact ⟨1,by decide,by decide,by simpa [Side] using h⟩
        · exact ⟨2,by decide,by decide,by simpa [Side] using h⟩
      obtain ⟨a,al,ar,au⟩ := pick (uu (F j).z)
      obtain ⟨b,bl,br,bv⟩ := pick (vv (F j).z)
      have m : border (mid a b) = false := by simp [border,al,ar,bl,br]
      exact ⟨mid a b,by rw [Claim,m]; exact ⟨f,d,au,bv⟩⟩
    · exact ⟨corner 0 4,show Free (F j).z ∧ Outer (F j).z from ⟨f,d⟩⟩
    · exact ⟨corner 1 4,show Free (F j).z ∧ Outer (cw (F j).z) from ⟨f,d⟩⟩
    · exact ⟨corner 2 4,show Free (F j).z ∧ Outer (cw (cw (F j).z)) from ⟨f,d⟩⟩
    · exact ⟨corner 3 4,show Free (F j).z ∧ Outer (cw (cw (cw (F j).z))) from ⟨f,d⟩⟩
  · unfold Free at f
    push Not at f
    obtain ⟨i,b,t⟩ := f
    exact ⟨i,by rwa [Claim,ite_eq_left b]⟩

theorem from_dist (r : I) (z w : V) : d2 (fromCorner r z) (fromCorner r w) = d2 z w := by
  have d (z w : V) : d2 (cw z) (cw w) = d2 z w := by
    rw [d2_tilt,d2_tilt,uu_cw,vv_cw,uu_cw,vv_cw]; ring
  fin_cases r
  · rfl
  · exact d _ _
  · exact (d (cw z) (cw w)).trans (d _ _)
  · exact (d (cw (cw z)) (cw (cw w))).trans ((d (cw z) (cw w)).trans (d _ _))

theorem remaining_small {i : Idx} (a : remaining i z) (b : remaining i w) : d2 z w < 1 := by
  rcases i with ⟨r,l⟩|⟨m,n⟩
  · change Outer (fromCorner r z) at a
    change Outer (fromCorner r w) at b
    rw [← from_dist r,d2_cart]
    obtain ⟨e,f,g,h⟩ := a
    obtain ⟨k,l',m,n⟩ := b
    apply small_gap <;> rw [abs_le] <;> constructor <;> linarith only [e,f,g,h,k,l',m,n]
  · have t {x y : ℝ} {u : I} (c : |x| ≤ 571/1000) (d : |y| ≤ 571/1000)
        (h : Side u x) (k : Side u y) : |x-y| ≤ 3/5 := by
      unfold Side at h k
      rw [abs_le] at c d ⊢
      by_cases e : u = 1
      · rw [ite_eq_left e] at h k
        constructor <;> linarith only [c.1,d.1,h,k]
      · rw [ite_eq_right e] at h k
        constructor <;> linarith only [c.2,d.2,h,k]
    rw [d2_tilt]
    exact small_gap (t a.1.1 b.1.1 a.2.1 b.2.1) (t a.1.2 b.1.2 a.2.2 b.2.2)

theorem full (s : Supply) (p : Packing answer F) :
    ∃ g : Idx ≃ Fin 40, ∀ i, Claim i (F (g i)).z := by
  choose c hc using slot_exists s p
  have a : Function.Injective c := by
    intro j k e
    have a := hc j
    have b := hc k
    rw [e] at a
    unfold Claim at a b
    by_cases g : border (c k)
    · rw [ite_eq_left g] at a b
      exact same_window p a b
    · rw [ite_eq_right g] at a b
      exact near_same p (remaining_small a.2 b.2)
  have b := (Fintype.bijective_iff_injective_and_card c).mpr
    ⟨a,by rw [count,Fintype.card_fin]⟩
  let e := Equiv.ofBijective c b
  refine ⟨e.symm,fun i => ?_⟩
  have t : Claim (e (e.symm i)) (F (e.symm i)).z := hc _
  rwa [e.apply_symm_apply] at t

theorem outer_exists (s : Supply) (p : Packing answer F) :
    ∃ j, Free (F j).z ∧ Outer (F j).z := by
  obtain ⟨g,t⟩ := full s p
  exact ⟨g (corner 0 4),t (corner 0 4)⟩

def Quad (z : V) (i j : I) := Free z ∧ Inner z ∧ Side i (uu z) ∧ Side j (vv z)

theorem quadrants (s : Supply) (p : Packing answer F) :
    ∃ g : Idx ≃ Fin 40, Quad (F (g (mid 1 1))).z 1 1 ∧ Quad (F (g (mid 1 2))).z 1 2 ∧
      Quad (F (g (mid 2 1))).z 2 1 ∧ Quad (F (g (mid 2 2))).z 2 2 := by
  obtain ⟨g,t⟩ := full s p
  exact ⟨g,t (mid 1 1),t (mid 1 2),t (mid 2 1),t (mid 2 2)⟩

end Gobel.Equality
#print axioms Gobel.Equality.full
#print axioms Gobel.Equality.outer_exists
#print axioms Gobel.Equality.quadrants
