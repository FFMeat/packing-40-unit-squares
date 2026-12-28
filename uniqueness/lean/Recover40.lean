import Inside40
import Touch40

/-! Return all the centres to the same packing. Different views may pick
different nearest marks, so a common index is only inferred from separation. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {F : Board} {i : Idx}

def Exact (F : Board) (i : Idx) := ∃ j, (F j).z = (ref i).z

theorem from_turn (e : Exact (turn F) i) : Exact F (spin i) := by
  obtain ⟨j,h⟩ := e
  rw [turned,← cw_ref i] at h
  have q := congrArg J h
  exact ⟨j,by simpa [J,cw] using q⟩

theorem from_flip (e : Exact (flip F) i) : Exact F (reflect i) := by
  obtain ⟨j,h⟩ := e
  rw [flipped] at h
  have q := congrArg sw h
  exact ⟨j,by rw [← sw_ref]; simpa [sw] using q⟩

theorem bottom0 (s : Supply) (p : Packing answer F) : Exact F (corner 0 0) := by
  obtain ⟨a,b,c,w,_,_,q⟩ := arm s p
  obtain ⟨d,e,r,m,_,_,t⟩ := arm s (flip_pack p)
  have v : Window (F d).z (corner 0 0) := ⟨m.2,m.1⟩
  have j := same_window p w v
  refine ⟨a,Prod.ext q.ax ?_⟩
  rw [j]
  exact t.ax

theorem bottom1 (s : Supply) (p : Packing answer F) : Exact F (corner 0 1) := by
  obtain ⟨a,b,c,_,w,_,q⟩ := arm s p
  obtain ⟨k,f,e⟩ := outside_exact s p
  have l := (depths (p.1 b).1 (p.1 b).2).2.2.1
  have r : (F b).z.2-(1/2-answer/2) ≤ 1/20 := (abs_le.mp w.2).2
  have g := separate p (f.other (i:=corner 0 1) (by decide) w)
  have x : xy (F b).z = 3/2 := by simp [xy,q.bx]
  rw [e,d2_cart,xy_loc,yy_loc,x] at g
  have u : yy (F b).z ≤ 11/20 := by unfold yy; linarith only [r]
  have v : yy (F b).z = 1/2 := by
    by_contra! e
    nlinarith only [u,g,lt_of_le_of_ne l (Ne.symm e)]
  refine ⟨b,Prod.ext q.bx ?_⟩
  change (F b).z.2 = 1/2-answer/2
  unfold yy at v
  linarith only [v]

theorem bottom2 (s : Supply) (p : Packing answer F) : Exact F (corner 0 2) := by
  obtain ⟨a,b,c,_,_,_,q⟩ := arm s p
  exact ⟨c,q.cz⟩

theorem at_corner (s : Supply) (p : Packing answer F) (l : K) : Exact F (corner 0 l) := by
  fin_cases l
  · exact bottom0 s p
  · exact bottom1 s p
  · exact bottom2 s p
  · exact from_flip (bottom1 s (flip_pack p))
  · obtain ⟨k,_,e⟩ := outside_exact s p
    exact ⟨k,e⟩
  · exact from_flip (bottom2 s (flip_pack p))

theorem grid0 (s : Supply) (p : Packing answer F) : Exact F (mid 0 0) := by
  obtain ⟨j,w⟩ := west_row s p 0
  obtain ⟨k,_,_,a,b⟩ := row s p 0
  have e : j = k := by
    apply near_same p
    rw [d2_tilt,w.tangent,a,gh0]
    have u := abs_le.mp w.normal
    have v := abs_le.mp b
    apply small_gap <;> rw [abs_le] <;> constructor <;>
      linarith only [u.1,u.2,v.1,v.2]
  subst k
  refine ⟨j,?_⟩
  change (F j).z = pt (h 0) (h 0)
  simpa only [a,w.tangent] using (back_uv (F j).z).symm

theorem grid_side (s : Supply) (p : Packing answer F) {j : I} (u : j = 1 ∨ j = 2) :
    Exact F (mid 0 j) := by
  obtain ⟨k,w⟩ := west_row s p j
  have a : uu (F k).z = h 0 := (no_inward s p w u).trans gh0.symm
  exact ⟨k,show (F k).z = pt (h 0) (h j) by
    simpa only [a,w.tangent] using (back_uv (F k).z).symm⟩

theorem grid_centre (s : Supply) (p : Packing answer F) : Exact F (mid 1 1) := by
  obtain ⟨j,_,x,y⟩ := (inner_pair s p).1
  exact ⟨j,show (F j).z = pt (h 1) (h 1) by
    simpa only [x,y,gh1] using (back_uv (F j).z).symm⟩

abbrev seed (i : Idx) := (∃ l, i = corner 0 l) ∨ i = mid 0 0 ∨ i = mid 0 1 ∨
  i = mid 0 2 ∨ i = mid 1 1

theorem orbit (i : Idx) : seed i ∨ seed (spin i) ∨ seed (spin (spin i)) ∨
    seed (spin (spin (spin i))) := by
  rcases i with ⟨r,k⟩|⟨a,b⟩
  · fin_cases r
    · exact Or.inl (Or.inl ⟨k,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨k,rfl⟩)))
    · exact Or.inr (Or.inl (Or.inl ⟨k,rfl⟩))
  · fin_cases a <;> fin_cases b <;>
      simp [seed,spin,mid,corner,Fin.sub_def]

theorem every (s : Supply) (p : Packing answer F) (i : Idx) : Exact F i := by
  have pick {G : Board} (q : Packing answer G) {j : Idx} (a : seed j) : Exact G j := by
    rcases a with ⟨l,rfl⟩|rfl|rfl|rfl|rfl
    · exact at_corner s q l
    · exact grid0 s q
    · exact grid_side s q (Or.inl rfl)
    · exact grid_side s q (Or.inr rfl)
    · exact grid_centre s q
  rcases orbit i with t|t|t|t
  · exact pick p t
  · rw [← spin_four i]
    exact from_turn (from_turn (from_turn (pick (turn_pack (turn_pack (turn_pack p))) t)))
  · rw [← spin_four i]
    exact from_turn (from_turn (pick (turn_pack (turn_pack p)) t))
  · rw [← spin_four i]
    exact from_turn (pick (turn_pack p) t)

theorem rigidity_of_supply (s : Supply) (p : Packing answer F) :
    ∃ f : Idx ≃ Fin 40, ∀ i,
      (F (f i)).z = (ref i).z ∧ Axis (F (f i)).u (ref i).u ∧
      ∀ x, (F (f i)).closed x ↔ (ref i).closed x := by
  choose j h using every s p
  have inj : Function.Injective j := by
    intro i k e
    by_contra n
    have w := (h i).symm.trans ((congrArg (fun r => (F r).z) e).trans (h k))
    have g := gap (scene i) (scene k) (feasible.2 i k n)
    simp [w,d2] at g
    norm_num at g
  let f := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr
    ⟨inj,by rw [count,Fintype.card_fin]⟩)
  have q : Packing answer (F ∘ f) :=
    ⟨fun i => p.1 (f i),fun i k n => p.2 _ _ (f.injective.ne n)⟩
  exact ⟨f,fun i => ⟨h i,Touch.by_centres q scene h partner i⟩⟩

end Gobel.Equality
#print axioms Gobel.Equality.every
#print axioms Gobel.Equality.rigidity_of_supply
