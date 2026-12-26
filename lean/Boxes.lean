import Ten

noncomputable section
namespace Gobel
open Sq29

def Box (v w : V) (e : ℝ) := |v.1-w.1| ≤ e ∧ |v.2-w.2| ≤ e
def Close (v w : V) := Box v w (1/100)
def Cone (v : V) := |v.1| ≤ 1 ∧ |v.2| ≤ 1
structure Near (T : Tile) (z u : V) : Prop where
  valid : T.unit
  pos : Close T.z z
  dir : Close T.u u

variable {v w u q : V} {r : ℝ}

theorem close_self (v : V) : Close v v := by norm_num [Close,Box]

theorem unit_box (a : dot v v = 1) : Cone v := by
  unfold dot at a
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [a,sq_nonneg v.1,sq_nonneg v.2]

theorem dot_error (b : Box v w r) (h : Cone u) :
    |dot v u-dot w u| ≤ 2*r := by
  have m : |(v.1-w.1)*u.1| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h.1).trans b.1
  have n : |(v.2-w.2)*u.2| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans b.2
  unfold dot
  rw [show v.1*u.1+v.2*u.2-(w.1*u.1+w.2*u.2) =
    (v.1-w.1)*u.1+(v.2-w.2)*u.2 by ring]
  exact (abs_add_le _ _).trans (by linarith only [m,n])

theorem cone_frame {d x : V} (a : dot d d=1) (h : |dot d x| ≤ 1/2)
    (k : |dot (J d) x| ≤ 1/2) : Cone x := by
  have j := unit_box a
  have m := unit_box (show dot (J d) (J d)=1 by rw [dot_JJ,a])
  have e (z w : ℝ) (p : |z| ≤ 1) (q : |w| ≤ 1) :
      |dot d x*z + dot (J d) x*w| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [h,k,mul_le_of_le_one_right (abs_nonneg (dot d x)) p,
      mul_le_of_le_one_right (abs_nonneg (dot (J d) x)) q]
  have y : Cone (dot d x • d + dot (J d) x • J d) :=
    ⟨e _ _ j.1 m.1,e _ _ j.2 m.2⟩
  rw [decomp a] at y
  exact y

theorem scalar_error {n d x y : V} (h : Close n d) (p : dot n n=1)
    (k : Cone y) (u : Box x y r) :
    |dot n x-dot d y| ≤ 2*r+2/100 := by
  have a := dot_error u (unit_box p)
  rw [dot_comm x n,dot_comm y n] at a
  have b := dot_error (r:=1/100) h k
  rw [show dot n x-dot d y = (dot n x-dot n y)+(dot n y-dot d y) by ring]
  exact (abs_add_le _ _).trans (by linarith only [a,b])

theorem close_quarter (h : Close v w) : Close (J v) (J w) := by
  constructor
  · change |-v.2 - -w.2| ≤ _
    rw [show -v.2 - -w.2 = -(v.2-w.2) by ring, abs_neg]
    exact h.2
  · exact h.1

theorem near_cross {l : Line} {T : Tile} {z : V} {t : ℝ} (h : Near T z l.d)
    (p : |dot l.d (l.atX t-z)| ≤ 1/4)
    (m : |dot (J l.d) (l.atX t-z)| ≤ 1/4) : Cross l T t := by
  have d := l.unit
  have a := dot_error (r:=1/100) h.dir (unit_box d)
  rw [d] at a
  have e : 49/50 ≤ proj l T := by unfold proj; linarith only [(abs_le.mp a).1]
  refine ⟨h.valid,by linarith only [e],?_,?_⟩
  · have j := dot_error (r:=1/100) h.dir
      (unit_box (show dot (J l.d) (J l.d)=1 by rw [dot_JJ,d]))
    rw [dot_J_right,sub_zero,dot_comm] at j
    have k := dot_error (r:=1/100) h.pos
      (unit_box (show dot (J l.d) (J l.d)=1 by rw [dot_JJ,d]))
    rw [dot_comm T.z,dot_comm z] at k
    rw [dot_sub]
    simp [Line.atX] at m
    apply lt_of_le_of_lt (a := |dot (J l.d) l.o - dot (J l.d) T.z| + |dot (J l.d) T.u|/2)
      (b:=27/100+1/100)
    · have g : |dot (J l.d) l.o-dot (J l.d) T.z| ≤ 27/100 := by
        apply abs_le.mpr
        constructor <;> linarith only [(abs_le.mp m).1,(abs_le.mp m).2,(abs_le.mp k).1,(abs_le.mp k).2]
      linarith only [g,j]
    · linarith only [e]
  · have k := cone_frame d (x:=l.atX t-z) (by linarith only [p]) (by linarith only [m])
    have u : Box (l.atX t-T.z) (l.atX t-z) (1/100) := by
      simp only [Box,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_left, abs_sub_comm z.1 T.z.1,
        abs_sub_comm z.2 T.z.2]
      exact h.pos
    have g := scalar_error h.dir h.valid k u
    unfold coord
    have b := abs_le.mp g
    rw [abs_lt]
    constructor <;> linarith only [b.1,b.2,(abs_le.mp p).1,(abs_le.mp p).2]

end Gobel
