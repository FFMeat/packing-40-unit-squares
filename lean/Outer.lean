import Forty

noncomputable section
namespace Gobel
open Sq29

variable {P : Plan} {L t v : ℝ} {j : I}

theorem gh0 : h 0 = -(3/2) := by norm_num [h]
theorem gh1 : h 1 = -(1/2) := by norm_num [h]
theorem gh2 : h 2 = 1/2 := by norm_num [h]
theorem gh3 : h 3 = 3/2 := by norm_num [h]

theorem Good.grid (p : Good P) (i j : I) : Near (P (mid i j)) (pt (h i) (h j)) diag :=
  p.at_ref (mid i j)

theorem Good.row (p : Good P) (e : |v-h j|≤1/4) :
    Bridge (lane v) (P (mid 0 j)) (P (mid 1 j)) (P (mid 2 j)) (P (mid 3 j)) := by
  refine grid_row (t:=h j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · rw [← gh0]; exact p.grid _ _
  · rw [← gh1]; exact p.grid _ _
  · rw [← gh2]; exact p.grid _ _
  · rw [← gh3]; exact p.grid _ _
  all_goals
    apply p.pack.2
    simp [mid]

theorem Good.arm (p : Good P) :
    Arm answer (P (corner 0 0)) (P (corner 0 1)) (P (corner 0 2)) :=
  near_arm (p.at_ref (corner 0 0)) (p.at_ref (corner 0 1)) (p.at_ref (corner 0 2))
    (p.pack.1 _).2 (p.pack.1 _).2 (p.pack.2 _ _ (by decide)) (p.pack.2 _ _ (by decide))

def far (P : Plan) (k : K) := swT (cwT (cwT (P (corner 2 k))))

theorem Good.ten (p : Good P) :
    Ten answer (P (corner 0 0)) (P (corner 0 1)) (P (corner 0 2))
      (P (mid 0 0)) (P (mid 1 0)) (P (mid 2 0)) (P (mid 3 0))
      (far P 0) (far P 3) (far P 5) := by
  refine ⟨p.arm,p.rotate.rotate.flipped,?_,?_,?_,p.pack.2 _ _ (by decide),?_⟩
  · rw [same_line]
    apply p.row
    rw [gh0,abs_le]
    constructor <;> linarith only [roots.1,roots.2]
  · apply near_left _ (p.at_ref (corner 0 2))
    simpa only [gh0] using p.grid 0 0
  · apply near_right
    · simpa only [gh0,gh3] using p.grid 3 0
    · exact sw_near (p.rotate.rotate.at_ref (corner 0 5))
  · rw [far,flip_sw]
    exact p.pack.2 _ _ (by decide)

theorem Good.bottom (p : Good P) :
    ArmLock answer (P (corner 0 0)) (P (corner 0 1)) (P (corner 0 2)) :=
  (p.ten.equality le_rfl).2.1

theorem local_bound (pack : Packing L P) (n : Nearby P) : answer ≤ L := by
  rcases le_total L answer with k|k
  · have p := weaker pack k n
    have w := p.bottom
    let A := P (corner 0 0)
    have v := (abs_le.mp ((pack.1 (corner 0 0)).2 (A.point (-(1/2)) 0)
      ⟨-(1/2),0,by norm_num,by norm_num,rfl⟩).1).1
    simp [A,Tile.point,w.au,w.ax,ex] at v
    linarith only [v]
  · exact k

end Gobel
