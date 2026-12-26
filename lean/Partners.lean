import Forty

noncomputable section
namespace Gobel
open Sq29

def Friend (i : Idx) := ∃ j, i ≠ j ∧ Axis (ref i).u ((ref j).z-(ref i).z)

theorem friend_corner (k : K) : Friend (corner 0 k) := by
  fin_cases k
  · refine ⟨corner 0 1,by decide,Or.inl ?_⟩
    change loc (3/2) (1/2)-loc (1/2) (1/2)=ex
    ext <;> simp [loc,ex]; ring
  · refine ⟨corner 0 2,by decide,Or.inl ?_⟩
    change loc (5/2) (1/2)-loc (3/2) (1/2)=ex
    ext <;> simp [loc,ex]; ring
  · refine ⟨corner 0 1,by decide,Or.inr (Or.inl ?_)⟩
    change loc (3/2) (1/2)-loc (5/2) (1/2)= -ex
    ext <;> simp [loc,ex]; ring
  · refine ⟨corner 0 4,by decide,Or.inl ?_⟩
    change loc (3/2) (3/2)-loc (1/2) (3/2)=ex
    ext <;> simp [loc,ex]; ring
  · refine ⟨corner 0 3,by decide,Or.inr (Or.inl ?_)⟩
    change loc (1/2) (3/2)-loc (3/2) (3/2)= -ex
    ext <;> simp [loc,ex]; ring
  · refine ⟨corner 0 3,by decide,Or.inr (Or.inr (Or.inr ?_))⟩
    change loc (1/2) (3/2)-loc (1/2) (5/2)= -J ex
    ext <;> simp [loc,ex,J]; ring

theorem friend_spin {i : Idx} (f : Friend i) : Friend (spin i) := by
  obtain ⟨j,m,b⟩ := f
  refine ⟨spin j,spin_inj.ne m,?_⟩
  rw [← spin_ref i,← spin_ref j] at b
  change Axis (ref (spin i)).u (cw (ref (spin j)).z - cw (ref (spin i)).z) at b
  have r := congrArg J (show cw (ref (spin j)).z-cw (ref (spin i)).z =
    cw ((ref (spin j)).z-(ref (spin i)).z) by ext <;> simp [cw]; ring)
  have t (v : V) : J (cw v) = v := by simp [J,cw]
  rw [t] at r
  rw [← r]
  rcases b with p|p|p|p
  · exact Or.inr (Or.inr (Or.inl (by rw [p])))
  · exact Or.inr (Or.inr (Or.inr (by rw [p,J_neg])))
  · exact Or.inr (Or.inl (by rw [p,J_J]))
  · exact Or.inl (by rw [p,J_neg,J_J,neg_neg])

theorem friend_grid (i j : I) : Friend (mid i j) := by
  have m : ∃ l, l≠i ∧ (h l-h i=1 ∨ h l-h i= -1) := by
    fin_cases i
    · exact ⟨1,by decide,Or.inl (by norm_num [h])⟩
    · exact ⟨2,by decide,Or.inl (by norm_num [h])⟩
    · exact ⟨3,by decide,Or.inl (by norm_num [h])⟩
    · exact ⟨2,by decide,Or.inr (by norm_num [h])⟩
  obtain ⟨l,g,w⟩ := m
  refine ⟨mid l j,by simp [mid,g.symm],?_⟩
  change Axis diag (pt (h l) (h j)-pt (h i) (h j))
  have e : pt (h l) (h j)-pt (h i) (h j)=(h l-h i) • diag := by
    rw [pt,pt,add_sub_add_right_eq_sub,sub_smul]
  rw [e]
  rcases w with k|k
  · exact Or.inl (by rw [k,one_smul])
  · exact Or.inr (Or.inl (by rw [k,neg_smul,one_smul]))

theorem partner (i : Idx) : Friend i := by
  rcases i with ⟨r,k⟩|⟨a,b⟩
  · fin_cases r
    · exact friend_corner k
    · exact friend_spin (friend_corner k)
    · exact friend_spin (friend_spin (friend_corner k))
    · exact friend_spin (friend_spin (friend_spin (friend_corner k)))
  · exact friend_grid a b

end Gobel
