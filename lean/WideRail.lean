import WideFlat

noncomputable section
namespace Gobel
open Sq29

namespace Wide
variable {a b c s x y L t : ℝ} {u v w n z : V} {A B C T W X Y Z : Tile}

def rail (t : ℝ) : Line := ⟨loc 0 t,ex,by simp [dot,ex]⟩

theorem Flat.level (h : Flat A x L) (l : 1/2≤t) (r : t≤9/10) : Cross (rail t) A x := by
  have a := h.ahead
  have b := h.narrow
  have c := (unit_box h.valid).1
  have u := h.pos.1
  have v := h.pos.2
  simp only [loc] at u v
  have w := (fits_iff.mp h.fit).2
  simp [width,J,ey,dot] at w
  have e : |t-answer/2-A.z.2| ≤ 41/100 := by
    rw [abs_le]
    constructor <;> linarith only [w,l,r,(abs_le.mp v).2,h.small,neg_le_abs A.z.2,
      le_abs_self A.u.1,a,abs_nonneg A.u.2]
  refine ⟨h.valid,?_,?_,?_⟩
  · simpa [proj,rail,ex,dot] using (show 0<A.u.1 by linarith only [a])
  · simp [rail,loc,ex,dot,J,proj]
    linarith only [e,a,b]
  · have j : |A.u.1*(x-answer/2-A.z.1)| ≤ 1/20 := by
      rw [abs_mul,abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) c).trans u
    have k : |A.u.2*(t-answer/2-A.z.2)| ≤ 11/100*(41/100) := by
      rw [abs_mul]
      exact mul_le_mul b e (abs_nonneg _) (by norm_num)
    simp [coord,Line.atX,rail,loc,ex,dot,show -(answer/2) + x = x-answer/2 by ring]
    apply (abs_add_le _ _).trans_lt
    linarith only [j,k]

theorem front_wall (h : Flat A (1/2) L) (p : L < answer)
    (l : 1/2 ≤ t) (r : t ≤ 9/10) : 0 < west (rail t) A := by
  by_contra! k
  have w := h.level l r
  obtain ⟨v,g,m⟩ := exists_between (show (0:ℝ)<min ((answer-L)/2) (east (rail t) A)
    from lt_min (by linarith only [p]) (by linarith only [w.ticks.2]))
  obtain ⟨i,j,a,b,e⟩ := w.inner (k.trans_lt g) (m.trans_le (min_le_right _ _))
  have z := (abs_le.mp (h.fit _ ⟨i,j,a.le,b.le,e⟩).1).1
  simp [rail,Line.atX,loc,ex] at z
  linarith only [z,m.trans_le (min_le_left _ _)]

structure End (L : ℝ) (A B C : Tile) : Prop where
  a : Flat A (1/2) L
  b : Flat B (3/2) L
  c : Flat C (5/2) L
  ab : Apart A B
  bc : Apart B C

theorem project_toe (h : End L A B C) (p : L < answer)
    (l : 1/2 ≤ t) (r : t ≤ 9/10) :
    0 < C.u.1*((toe C).1-(elbow answer).1)+C.u.2*((toe C).2-(elbow answer).2+(1-t)) := by
  have a := h.a.level l r
  have b := h.b.level l r
  have c := h.c.level l r
  have w : 3 < east (rail t) C := by
    linarith only [front_wall h.a p l r,a.cost,b.cost,c.cost,
      a.ordered b h.ab (by norm_num),b.ordered c h.bc (by norm_num)]
  have v := (incr c.forward) w
  rw [face_out c.forward] at v
  have u := c.valid
  unfold Tile.unit dot at u
  simp [coord,dot,Line.atX,rail,loc,ex,elbow,toe,Tile.point,J] at v ⊢
  linarith only [v,u]

end Wide

end Gobel
