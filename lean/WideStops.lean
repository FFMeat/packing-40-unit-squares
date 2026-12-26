import WideEnd
import WideLine

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

def RowCell (T : Tile) (t : ℝ) :=
  T.unit ∧ Box T.z (site t) (1/20) ∧ Tilt T.u

theorem RowCell.cross (s : RowCell T t) : Cross (ray answer) T t :=
  follow s.2.1 s.1 s.2.2

theorem west_stop (s : RowCell T (1/2)) (h : Paid v) (k : ¬T.inner v) :
    0 < west (ray answer) T := by
  have r := s.2.2
  have j : Box T.z (pt (-(3/2)) (-(3/2))) (1/20) := by
    simpa only [site,show (1/2:ℝ)-2= -(3/2) by norm_num] using s.2.1
  obtain ⟨f,g,l⟩ := offer h j r.xlo r.xhi r.ylo r.yhi
  have t : dot T.u (v-T.z) ≤ -(1/2) := by
    by_contra! b
    apply k
    exact (inner_proj s.1 _).mpr ⟨abs_lt.mpr ⟨b,g⟩,f⟩
  apply (incr s.cross.forward).lt_iff_lt.mp
  rw [face_in s.cross.forward]
  change 0 < dot T.u (v-elbow answer) at l
  rw [dot_sub] at t l
  rw [show coord (ray answer) T 0 = dot T.u (elbow answer-T.z) by
    simp [coord,ray,Line.atX],dot_sub]
  linarith only [t,l]

theorem east_stop (s : RowCell T (7/2)) (h : Paid v) (k : ¬T.inner (rev v)) :
    east (ray answer) T < 4 := by
  have r := s.2.2
  have j : Box (rev T.z) (pt (-(3/2)) (-(3/2))) (1/20) := by
    have e : rev (site (7/2)) = pt (-(3/2)) (-(3/2)) := by
      ext <;> simp [rev,site,pt,diag,J] <;> ring
    rw [← e]
    simp only [Box,rev,neg_sub_neg,abs_sub_comm (site (7/2)).1,abs_sub_comm (site (7/2)).2]
    exact ⟨s.2.1.2,s.2.1.1⟩
  obtain ⟨f,g,l⟩ := offer h j r.ylo r.yhi r.xlo r.xhi
  have d (y : V) : dot T.u (rev y-T.z) = -dot (T.u.2,T.u.1) (y-rev T.z) := by
    simp [dot,rev];ring
  have a : dot (J T.u) (rev v-T.z) = dot (J (T.u.2,T.u.1)) (v-rev T.z) := by
    simp [dot,rev,J];ring
  have t : 1/2 ≤ dot T.u (rev v-T.z) := by
    by_contra! b
    apply k
    apply (inner_proj s.1 _).mpr
    exact ⟨abs_lt.mpr ⟨by rw [d]; linarith only [g],b⟩,by rw [a];exact f⟩
  apply (incr s.cross.forward).lt_iff_lt.mp
  rw [face_out s.cross.forward,← run_answer,coord,diag_length,d]
  rw [d] at t
  rw [dot_sub] at t l ⊢
  linarith only [t,l]

end Wide

end Gobel
