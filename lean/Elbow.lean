import ElbowPrice

noncomputable section
namespace Gobel
open Sq29

variable {L : ℝ} {A B C : Tile}

def foot (L : ℝ) : Line := ⟨(-L/2,3/4-L/2),ex, by simp [dot,ex]⟩
def elbow (L : ℝ) : V := (3-L/2,1-L/2)
def toe (C : Tile) : V := C.point (1/2) (1/2)

theorem toe_closed (C : Tile) : C.closed (toe C) :=
  ⟨1/2,1/2,by norm_num,by norm_num,rfl⟩

theorem Cross.first (a : Cross (foot L) A (1/2)) (h : A.fits L) :
    0 ≤ west (foot L) A := by
  by_contra! bad
  obtain ⟨x,k,m⟩ := exists_between bad
  obtain ⟨r,s,g,j,t⟩ := a.inner k (by linarith only [m,a.ticks.2])
  have z := (abs_le.mp (h _ ⟨r,s,g.le,j.le,t⟩).1).1
  simp [Line.atX,foot,ex] at z
  linarith only [z,m]

structure Arm (L : ℝ) (A B C : Tile) : Prop where
  a : Cross (foot L) A (1/2)
  b : Cross (foot L) B (3/2)
  c : Cross (foot L) C (5/2)
  start : A.fits L
  ab : Apart A B
  bc : Apart B C
  floor : C.fits L
  ahead : 9/10 < C.u.1
  narrow : |C.u.2| < 1/10
  mid : |(toe C).2 - (elbow L).2| < 1/10

theorem Arm.chain (h : Arm L A B C) :
    0 ≤ west (foot L) A ∧ east (foot L) A ≤ west (foot L) B ∧
    east (foot L) B ≤ west (foot L) C ∧ 3 ≤ east (foot L) C := by
  have a := h.a.first h.start
  have b := h.a.ordered h.b h.ab (by norm_num)
  have c := h.b.ordered h.c h.bc (by norm_num)
  exact ⟨a,b,c,by linarith only [a,b,c,h.a.cost,h.b.cost,h.c.cost]⟩

theorem Arm.front (h : Arm L A B C) :
    Front ((toe C).1-(elbow L).1) ((toe C).2-(elbow L).2) C.u.1 C.u.2 := by
  have u := h.c.valid
  refine ⟨u,h.ahead,h.narrow,h.mid,?_,?_,?_⟩
  · have j := (abs_le.mp (h.floor (C.point (1/2) (-(1/2)))
      ⟨1/2,-(1/2),by norm_num,by norm_num,rfl⟩).2).1
    simp [elbow,toe,Tile.point,J] at j ⊢
    linarith only [j]
  · have j := (abs_le.mp (h.floor (C.point (-(1/2)) (-(1/2)))
      ⟨-(1/2),-(1/2),by norm_num,by norm_num,rfl⟩).2).1
    simp [elbow,toe,Tile.point,J] at j ⊢
    linarith only [j]
  · have m := (incr h.c.forward).monotone h.chain.2.2.2
    rw [face_out h.c.forward] at m
    unfold Tile.unit dot at u
    simp [coord,dot,Line.atX,foot,ex,elbow,toe,Tile.point,J] at m ⊢
    linarith only [m,u]

theorem Arm.guarantee (h : Arm L A B C) {n : V} (inc : Inclined n.1 n.2) :
    0 ≤ dot n (toe C - elbow L) ∧
    (dot n (toe C - elbow L) ≤ 0 → toe C = elbow L ∧ C.u = ex) := by
  obtain ⟨j,k⟩ := weighted_front h.front inc
  refine ⟨j,fun g => ?_⟩
  obtain ⟨x,y,c,s⟩ := k g
  exact ⟨Prod.ext (sub_eq_zero.mp x) (sub_eq_zero.mp y), Prod.ext c s⟩

theorem Arm.straight (h : Arm L A B C) (e : toe C = elbow L) (u : C.u = ex) :
    A.u = ex ∧ B.u = ex ∧ A.z.1 = 1/2-L/2 ∧ B.z.1 = 3/2-L/2 ∧
    C.z = (5/2-L/2,1/2-L/2) := by
  obtain ⟨a,b,c,_⟩ := h.chain
  have x := h.a.cost
  have y := h.b.cost
  have z := h.c.cost
  have k : C.z = (5/2-L/2,1/2-L/2) := by
    have j := congrArg Prod.fst e
    have m := congrArg Prod.snd e
    simp [toe,Tile.point,u,ex,J,elbow] at j m
    ext <;> simp <;> linarith only [j,m]
  have q := face_out h.c.forward
  have r : east (foot L) C = 3 := by
    change dot C.u ((foot L).atX (east (foot L) C) - C.z) = _ at q
    rw [u,ex_dot,k] at q
    change -L/2 + east (foot L) C * 1 - (5/2-L/2) = 1/2 at q
    linarith only [q]
  obtain ⟨j,m⟩ := h.a.fixed (by linarith only [x,y,z,a,b,c,r])
  obtain ⟨i,n⟩ := h.b.fixed (by linarith only [x,y,z,a,b,c,r])
  refine ⟨j,i,?_,?_,k⟩
  · rw [show (foot L).d = ex from rfl,ex_dot] at m
    change A.z.1 - -L/2 = west (foot L) A + 1/2 at m
    linarith only [m,x,y,z,a,b,c,r]
  · rw [show (foot L).d = ex from rfl,ex_dot] at n
    change B.z.1 - -L/2 = west (foot L) B + 1/2 at n
    linarith only [n,x,y,z,a,b,c,r]

end Gobel
