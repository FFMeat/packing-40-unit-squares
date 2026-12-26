import Build

noncomputable section
namespace Gobel
open Sq29

variable {i j : Idx} {r b : I} {k l : K}

theorem turn_fit (a : (ref i).fits answer) : (ref (spin i)).fits answer := by
  have h : (cwT (ref (spin i))).fits answer := by
    change (rotate ref i).fits answer
    rwa [spin_ref]
  have m := cw_fits (cw_fits (cw_fits h))
  rwa [cw_four] at m

theorem turn_apart (a : Apart (ref i) (ref j)) :
    Apart (ref (spin i)) (ref (spin j)) := by
  have h : Apart (cwT (ref (spin i))) (cwT (ref (spin j))) := by
    change Apart (rotate ref i) (rotate ref j)
    rwa [spin_ref,spin_ref]
  have m := cw_apart (cw_apart (cw_apart h))
  rwa [cw_four,cw_four] at m

def Offset (a b : V) := 1 ≤ |a.1-b.1| ∨ 1 ≤ |a.2-b.2|

theorem onestep_gap (d : k≠l) : Offset (step k) (step l) := by
  fin_cases k <;> fin_cases l <;> first | exact False.elim (d rfl) | norm_num [Offset,step,loc,sub_sub_sub_cancel_right]

theorem flat_gap (a : corner 0 k ≠ corner r l) :
    Offset (step k) (quarter r (step l)) := by
  obtain ⟨_,x,_,y,_⟩ := step_box k
  obtain ⟨_,p,_,q,_⟩ := step_box l
  fin_cases r
  · exact onestep_gap (show k≠l from fun e => a (by rw [e]; rfl))
  · left
    change 1 ≤ |(step k).1 - -(step l).2|
    linarith only [x,q,neg_le_abs ((step k).1 - -(step l).2)]
  · left
    change 1 ≤ |(step k).1 - -(step l).1|
    linarith only [x,p,neg_le_abs ((step k).1 - -(step l).1)]
  · right
    change 1 ≤ |(step k).2 - -(step l).1|
    linarith only [y,p,neg_le_abs ((step k).2 - -(step l).1)]

theorem flat_clear (a : corner 0 k ≠ corner r l) :
    Apart (ref (corner 0 k)) (ref (corner r l)) := by
  rcases flat_gap a with t|t
  · apply apart_of_axis (scene _) (scene _) (show ex≠0 by simp [ex])
    change width ex ex + width ex ex ≤ |dot ex (step k-quarter r (step l))|
    rw [ex_dot,Prod.fst_sub,(width_xy ex).1]
    norm_num [mass,ex]; exact t
  · apply apart_of_axis (scene _) (scene _) (show ey≠0 by simp [ey])
    change width ex ey + width ex ey ≤ |dot ey (step k-quarter r (step l))|
    rw [ey_dot,Prod.snd_sub,(width_xy ex).2]
    norm_num [mass,ex]; exact t

theorem face_mid (k : K) (m n : I) : Apart (ref (corner 0 k)) (ref (mid m n)) := by
  apply apart_of_axis (scene _) (scene _) (show diag≠0 by
    intro g
    have v := dsq
    rw [g,zero_dot] at v
    norm_num at v)
  change width ex diag + width diag diag ≤ |dot diag (step k-pt (h m) (h n))|
  have w : width diag diag=1/2 := by simp [width,dsq]
  rw [dot_sub,along,w]
  linarith only [flat_height k,(h_range m).1,neg_le_abs (dot diag (step k)-h m)]

theorem first_clear (k : K) (j : Idx) (d : corner 0 k ≠ j) :
    Apart (ref (corner 0 k)) (ref j) := by
  rcases j with ⟨r,l⟩|⟨m,n⟩
  · exact flat_clear (r:=r) (l:=l) d
  · exact face_mid _ _ _

def Clear (i : Idx) := (ref i).fits answer ∧ ∀ j, i≠j → Apart (ref i) (ref j)

theorem Clear.spin_once (a : Clear i) : Clear (spin i) := by
  refine ⟨turn_fit a.1,fun j g => ?_⟩
  have k : i≠spin (spin (spin j)) := by
    intro e
    rw [e,spin_four] at g
    exact g rfl
  have t := turn_apart (a.2 _ k)
  rwa [spin_four] at t

theorem all_corners (r : I) (k : K) : Clear (corner r k) := by
  have a : Clear (corner 0 k) := ⟨upright_fit k,first_clear k⟩
  fin_cases r
  · exact a
  · exact a.spin_once
  · exact a.spin_once.spin_once
  · exact a.spin_once.spin_once.spin_once

theorem feasible : Packing answer ref := by
  constructor
  · intro i
    refine ⟨scene i,?_⟩
    rcases i with ⟨r,k⟩|⟨m,n⟩
    · exact (all_corners r k).1
    · exact centre_fit m n
  intro i j g
  rcases i with ⟨r,k⟩|⟨m,n⟩
  · exact (all_corners r k).2 j g
  rcases j with ⟨r,k⟩|⟨a,b⟩
  · exact fun x p q => (all_corners r k).2 _ g.symm x q p
  · exact grid_apart (i:=m) (j:=n) (m:=a) (n:=b) g

theorem construction :
    IsLeast {L : ℝ | ∃ P, Packing L P ∧ Nearby P} answer ∧
    ∀ P, Packing answer P → Nearby P → P=ref := by
  refine ⟨⟨⟨ref,feasible,fun _ => ⟨close_self _,close_self _⟩⟩,?_⟩,
    fun _ g n => (local_rigid g n le_rfl).2⟩
  rintro L ⟨P,g,n⟩
  exact local_bound g n

end Gobel
