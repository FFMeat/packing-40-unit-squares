import Nominal

noncomputable section
namespace Gobel
open Sq29

variable {T C W X Y Z : Tile} {s t k v : ℝ} {z p q : V}

theorem Near.inc (h : Near T z diag) : Inclined T.u.1 T.u.2 := by
  obtain ⟨a,b⟩ := h.dir
  simp only [diag,abs_le] at a b
  constructor <;> linarith only [a.1,a.2,b.1,b.2,roots.1,roots.2]

theorem sees (h : Near T z diag) (g : Box q p (1/50))
    (r : |dot diag (p-z)|≤1/2) (f : |dot (J diag) (p-z)|≤1/4) :
    |dot (J T.u) (q-T.z)| < 1/2 ∧ |dot T.u (q-T.z)-dot diag (p-z)| ≤ 2/25 := by
  have j := cone_frame dsq r (show |dot (J diag) (p-z)|≤1/2 by linarith only [f])
  have u : Box (q-T.z) (p-z) (3/100) := by
    obtain ⟨a,b⟩ := g
    obtain ⟨c,d⟩ := h.pos
    simp only [Box,Prod.fst_sub,Prod.snd_sub,abs_le] at a b c d ⊢
    constructor <;> constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  have a := scalar_error h.dir h.valid j u
  have b := scalar_error (close_quarter h.dir)
    (show dot (J T.u) (J T.u)=1 by rw [dot_JJ]; exact h.valid) j u
  refine ⟨?_,by linarith only [a]⟩
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_le.mp f).1,(abs_le.mp f).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem near_left (w : Near W (pt (-(3/2)) (-(3/2))) diag)
    (c : Near C (loc (5/2) (1/2)) ex) : LooksLeft W C := by
  have p : dot diag (elbow answer - pt (-(3/2)) (-(3/2)))= -(1/2) := by
    rw [elbow_pt,dot_sub,along,along]
    norm_num
  obtain ⟨j,k⟩ := sees w (close_toe c) (by rw [p]; norm_num) (by
    rw [elbow_pt,dot_sub,across_pt,across_pt,abs_le]
    constructor <;> linarith only [roots.1,roots.2])
  rw [p] at k
  exact ⟨w.inc,j,by linarith only [(abs_le.mp k).2]⟩

theorem near_right (w : Near W (pt (3/2) (-(3/2))) diag)
    (c : Near C (loc (5/2) (1/2)) ex) : LooksRight W C := by
  have p : dot diag (rev (elbow answer) - pt (3/2) (-(3/2)))=1/2 := by
    rw [far_pt,dot_sub,along,along]
    norm_num
  have t : Box (rev (toe C)) (rev (elbow answer)) (1/50) := by
    simp only [Box,rev,neg_sub_neg,abs_sub_comm (elbow answer).1,abs_sub_comm (elbow answer).2]
    exact ⟨(close_toe c).2,(close_toe c).1⟩
  obtain ⟨j,k⟩ := sees w t (by rw [p]; norm_num) (by
    rw [far_pt,dot_sub,across_pt,across_pt,abs_le]
    constructor <;> linarith only [roots.1,roots.2])
  rw [p] at k
  exact ⟨w.inc,j,by linarith only [(abs_le.mp k).1]⟩

theorem grid_row (w : Near W (pt (-(3/2)) t) diag) (x : Near X (pt (-(1/2)) t) diag)
    (y : Near Y (pt (1/2) t) diag) (z : Near Z (pt (3/2) t) diag)
    (a : Apart W X) (b : Apart X Y) (c : Apart Y Z) (k : |v-t|≤1/4) :
    Bridge (lane v) W X Y Z := by
  refine ⟨?_,?_,?_,?_,a,b,c⟩
  · convert near_grid w k using 1
    norm_num
  · convert near_grid x k using 1
    norm_num
  · convert near_grid y k using 1
    norm_num
  · convert near_grid z k using 1
    norm_num

end Gobel
