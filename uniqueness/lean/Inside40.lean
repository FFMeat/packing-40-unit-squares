import West40
import Four40

/-! Four different central tiles give four separated centres. Even the
orientations are unnecessary for this step. The two middle tiles of each
outer row cannot move inwards either. -/
noncomputable section
namespace Gobel.Equality
open Sq29
variable {F : Board} {i : I} {k : Fin 40}

def central4 : Fin 4 → Idx
  | 0 => mid 1 1
  | 1 => mid 1 2
  | 2 => mid 2 1
  | _ => mid 2 2

theorem central4_inj : Function.Injective central4 := by
  unfold Function.Injective
  decide +kernel

theorem inner_pair (s : Supply) (p : Packing answer F) :
    (∃ j, Free (F j).z ∧ uu (F j).z = -(1/2) ∧ vv (F j).z = -(1/2)) ∧
    (∃ j, Free (F j).z ∧ uu (F j).z = -(1/2) ∧ vv (F j).z = 1/2) := by
  obtain ⟨g,a,b,c,d⟩ := quadrants s p
  let f (e : Fin 4) := g (central4 e)
  let X (e : Fin 4) := uu (F (f e)).z
  let Y (e : Fin 4) := vv (F (f e)).z
  have t (e : Fin 4) : Free (F (f e)).z ∧ Inner (F (f e)).z := by
    fin_cases e
    · exact ⟨a.1,a.2.1⟩
    · exact ⟨b.1,b.2.1⟩
    · exact ⟨c.1,c.2.1⟩
    · exact ⟨d.1,d.2.1⟩
  have fit : FourPoints.Fits X Y (1/2) := by
    refine ⟨fun e => tight s p (t e).1 (t e).2,?_⟩
    intro i j u
    have w : f i ≠ f j := g.injective.ne (central4_inj.ne u)
    have h := separate p w
    rw [d2_tilt] at h
    exact h
  obtain ⟨x,y⟩ := FourPoints.unit (by simp) fit 0
  obtain ⟨u,v⟩ := FourPoints.unit (by simp) fit 1
  have l : X 0 ≤ 0 := a.2.2.1
  have m : Y 0 ≤ 0 := a.2.2.2
  have n : X 1 ≤ 0 := b.2.2.1
  have r : 0 ≤ Y 1 := b.2.2.2
  rw [abs_of_nonpos l] at x
  rw [abs_of_nonpos m] at y
  rw [abs_of_nonpos n] at u
  rw [abs_of_nonneg r] at v
  exact ⟨⟨f 0,(t 0).1,show X 0 = -(1/2) by linarith only [x],
    show Y 0 = -(1/2) by linarith only [y]⟩,
    ⟨f 1,(t 1).1,show X 1 = -(1/2) by linarith only [u],v⟩⟩

theorem no_inward (s : Supply) (p : Packing answer F) (w : West F i k)
    (e : i = 1 ∨ i = 2) : uu (F k).z = -(3/2) := by
  have q : |h i| = 1/2 := by rcases e with rfl|rfl <;> norm_num [h]
  have a := no_outward s p w q
  have b := (abs_le.mp w.normal).2
  have f : ∃ j, Free (F j).z ∧ uu (F j).z = -(1/2) ∧ vv (F j).z = h i := by
    rcases e with rfl|rfl
    · rw [gh1]; exact (inner_pair s p).1
    · rw [gh2]; exact (inner_pair s p).2
  obtain ⟨j,g,x,y⟩ := f
  have d : j ≠ k := by rintro rfl; exact w.taken g
  have t := separate p d
  rw [d2_tilt,x,y,w.tangent] at t
  apply le_antisymm _ a
  by_contra! u
  nlinarith only [b,t,u]

theorem sealed_seam (s : Supply) (p : Packing answer F) (f : Free (F k).z)
    (z : V) (l : xy z + yy z = 4) (b : |xy z-yy z| ≤ 1) : ¬(F k).inner z := by
  have u : uu z = -2 := by
    apply mul_left_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)
    have t := sum_uv z
    unfold answer at t
    linarith only [l,t]
  have v : |vv z| ≤ 1 := by
    rw [abs_le] at b ⊢
    constructor <;> nlinarith only [b.1,b.2,sub_uv z,Wide.rr.1]
  have a : ∃ i : I, (i = 1 ∨ i = 2) ∧ |vv z-h i| ≤ 1/2 := by
    rw [abs_le] at v
    rcases le_total (vv z) 0 with e|e
    · exact ⟨1,Or.inl rfl,by rw [gh1,abs_le]; constructor <;> linarith only [v.1,e]⟩
    · exact ⟨2,Or.inr rfl,by rw [gh2,abs_le]; constructor <;> linarith only [v.2,e]⟩
  obtain ⟨i,r,h⟩ := a
  obtain ⟨j,w⟩ := west_row s p i
  apply west_miss p f w _ h
  rw [u,no_inward s p w r]
  norm_num

theorem outside_exact (s : Supply) (p : Packing answer F) :
    ∃ k, Free (F k).z ∧ (F k).z = loc (3/2) (3/2) := by
  obtain ⟨k,f,a⟩ := outer_exists s p
  obtain ⟨x,y⟩ := seam_exact s p f a (sealed_seam s p f)
  exact ⟨k,f,by simpa only [x,y] using (back_xy (F k).z).symm⟩

end Gobel.Equality
#print axioms Gobel.Equality.inner_pair
#print axioms Gobel.Equality.no_inward
#print axioms Gobel.Equality.outside_exact
