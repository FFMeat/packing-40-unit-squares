import Rim

noncomputable section
namespace Gobel
open Sq29

variable {P : Plan} {t : ℝ} {i j : I}

theorem lane_coord {T : Tile} (t x : ℝ) (a : T.u = diag) :
    coord (lane t) T x = -2 + x - dot diag T.z := by
  simp [coord,a,lane,Line.atX,dsq,along]

theorem Good.inner_rows (p : Good P) (k : |h j|=1/2) (i : I) : Long P i j := by
  have u := p.row (j:=j) (v:=h j) (by norm_num)
  obtain ⟨a,f⟩ := p.left_bound k
  obtain ⟨b,g⟩ := p.right_bound k
  apply pinned_slots (u.lock _ _) i
  · apply (incr u.w.forward).le_iff_le.mp
    rw [face_in u.w.forward,lane_coord _ _ a]
    linarith only [f]
  · apply (incr u.z.forward).le_iff_le.mp
    rw [face_out u.z.forward,lane_coord _ _ b]
    linarith only [g]

theorem Good.long (p : Good P) (i j : I) : Long P i j := by
  fin_cases j
  · exact p.south i
  · exact p.inner_rows (j:=1) (by rw [gh1]; norm_num) i
  · exact p.inner_rows (j:=2) (by rw [gh2]; norm_num) i
  · exact p.north i

theorem Good.transverse (p : Good P) (i j : I) :
    dot (J diag) (P (mid i j)).z = h j := by
  have v : ∀ k : I, 3-(3-k) = k := by decide
  have a := (p.rotate.long j (3-i)).2
  change dot diag (cw (P (mid (3-(3-i)) j)).z)=h j at a
  rwa [cw_along,v] at a

theorem tiles {A B : Tile} (x : A.z=B.z) (y : A.u=B.u) : A=B := by
  cases A
  cases B
  congr

theorem Good.central (p : Good P) (i j : I) : P (mid i j)=ref (mid i j) := by
  refine tiles ?_ (p.long i j).1
  change (P (mid i j)).z = pt (h i) (h j)
  have r := decomp dsq (P (mid i j)).z
  rw [(p.long i j).2,p.transverse] at r
  exact r.symm

end Gobel
