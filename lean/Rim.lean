import Seam

noncomputable section
namespace Gobel
open Sq29

variable {P : Plan} {t : ℝ} {i j : I}

def Long (P : Plan) (i j : I) := (P (mid i j)).u=diag ∧ dot diag (P (mid i j)).z=h i

theorem on_lane {A : Tile} {x : ℝ} (w : On (lane t) A x) :
    A.u=diag ∧ dot diag A.z=x-2 := by
  have k := w.2
  simp only [lane,dot_sub,along] at k
  exact ⟨w.1,by linarith only [k]⟩

theorem pinned_slots (e : Pinned (lane t) (P (mid 0 j)) (P (mid 1 j))
    (P (mid 2 j)) (P (mid 3 j))) (i : I) : Long P i j := by
  fin_cases i
  · change Long P 0 j
    rw [Long,gh0]
    convert on_lane e.1 using 2
    norm_num
  · change Long P 1 j
    rw [Long,gh1]
    convert on_lane e.2.1 using 2
    norm_num
  · change Long P 2 j
    rw [Long,gh2]
    convert on_lane e.2.2.1 using 2
    norm_num
  · change Long P 3 j
    rw [Long,gh3]
    convert on_lane e.2.2.2 using 2
    norm_num

theorem Good.south (p : Good P) (i : I) : Long P i 0 := by
  have k := (p.ten.equality le_rfl).2.2.2
  rw [same_line] at k
  exact pinned_slots k _

theorem cw2 (z : V) : cw (cw z) = -z := by ext <;> simp [cw]
theorem cw_along (z : V) : dot diag (cw z) = dot (J diag) z := by simp [dot,J,cw]; ring

theorem twice (P : Plan) (i j : I) :
    Gobel.rotate (Gobel.rotate P) (mid (3-i) (3-j)) = cwT (cwT (P (mid i j))) := by
  have m : ∀ k : I, 3-(3-k) = k := by decide
  change cwT (cwT (P (mid (3-(3-i)) (3-(3-j))))) = _
  rw [m,m]

theorem Good.north (p : Good P) (i : I) : Long P i 3 := by
  have g : Long (Gobel.rotate (Gobel.rotate P)) (3-i) (3-3) := p.rotate.rotate.south (3-i)
  rw [Long,twice,h_inv] at g
  simp only [cwT,cw2,dot_neg,neg_inj] at g
  exact g

theorem Good.left (p : Good P) (j : I) :
    (P (mid 0 j)).u=diag ∧ dot (J diag) (P (mid 0 j)).z=h j := by
  have a := p.rotate.north j
  change (P (mid 0 j)).u=diag ∧ dot diag (cw (P (mid 0 j)).z)=h j at a
  rwa [cw_along] at a

theorem Good.left_bound (p : Good P) (k : |h j|=1/2) :
    (P (mid 0 j)).u=diag ∧ -(3/2) ≤ dot diag (P (mid 0 j)).z := by
  obtain ⟨w,r⟩ := p.left j
  refine ⟨w,seam_stops p.socket k ?_ w r ?_⟩
  · rw [← gh0]
    exact p.grid _ _
  · apply p.pack.2
    simp [mid,corner]

theorem Good.right_bound (p : Good P) (k : |h j|=1/2) :
    (P (mid 3 j)).u=diag ∧ dot diag (P (mid 3 j)).z ≤ 3/2 := by
  have g := p.rotate.rotate.left_bound (j:=3-j) (by rw [h_inv,abs_neg,k])
  change (Gobel.rotate (Gobel.rotate P) (mid (3-3) (3-j))).u=diag ∧
    -(3/2) ≤ dot diag (Gobel.rotate (Gobel.rotate P) (mid (3-3) (3-j))).z at g
  rw [twice] at g
  simp only [cwT,cw2,dot_neg,neg_le_neg_iff] at g
  exact g

end Gobel
