import WideAxis

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

theorem select (w : V) : ∃ m, Axis w m ∧ |m.2| ≤ m.1 := by
  rcases le_total |w.2| |w.1| with h|h
  · rcases le_total 0 w.1 with l|l
    · exact ⟨w,.inl rfl,by simpa [abs_of_nonneg l] using h⟩
    · exact ⟨-w,.inr (.inl rfl),by simpa [abs_of_nonpos l] using h⟩
  · rcases le_total 0 w.2 with l|l
    · exact ⟨-J w,.inr (.inr (.inr rfl)),by simpa [J,abs_of_nonneg l] using h⟩
    · exact ⟨J w,.inr (.inr (.inl rfl)),by simpa [J,abs_of_nonpos l] using h⟩


theorem limits (h : 0≤s) (g : s≤c) (q : c+s≤11/10) (n : c*c+s*s=1) :
    99/100≤c ∧ s≤11/100 := by
  have v : c*c ≤ (11/10-s)^2 := by
    rw [← sq]
    exact pow_le_pow_left₀ (h.trans g) (by linarith only [q]) _
  have t : s ≤ 11/100 := by
    by_contra! k
    linarith only [v,n,k,mul_nonneg (sub_nonneg.mpr k.le)
      (show 0≤55/100-s by linarith only [g,q])]
  exact ⟨le_of_sq_le_sq (by linarith only [n,pow_le_pow_left₀ h t 2]) (h.trans g),t⟩

theorem flat_axis (a : A.unit) (w : A.fits L) (p : L ≤ answer)
    (k : Box A.z (loc x (1/2)) (1/20)) :
    ∃ u, Axis A.u u ∧ 99/100 ≤ u.1 ∧ |u.2| ≤ 11/100 := by
  obtain ⟨u,g,f⟩ := select A.u
  have v := same_box a g
  have h : (⟨A.z,u⟩ : Tile).fits L := fun y b => w y ((v y).mp b)
  have l := (fits_iff.mp h).2
  have t := k.2
  simp only [loc,abs_le] at t
  simp [width,J,ey,dot,abs_of_nonneg ((abs_nonneg _).trans f)] at l
  have m := g.norm a
  unfold dot at m
  refine ⟨u,g,limits (abs_nonneg _) f ?_ ?_⟩
  · linarith only [l,t.2,p,neg_le_abs A.z.2]
  · rwa [abs_mul_abs_self]

structure Flat (A : Tile) (x L : ℝ) : Prop where
  valid : A.unit
  small : L ≤ answer
  fit : A.fits L
  pos : Box A.z (loc x (1/2)) (1/20)
  ahead : 99/100 ≤ A.u.1
  narrow : |A.u.2| ≤ 11/100

theorem pick_flat (a : A.unit) (w : A.fits L) (p : L ≤ answer)
    (k : Box A.z (loc x (1/2)) (1/20)) :
    ∃ u, Axis A.u u ∧ Flat (⟨A.z,u⟩ : Tile) x L := by
  obtain ⟨u,g,t,r⟩ := flat_axis a w p k
  exact ⟨u,g, g.norm a, p, fun y b => w y ((same_box a g y).mp b),k,t,r⟩

end Wide

end Gobel
