import Boxes

noncomputable section
namespace Gobel
open Sq29

def loc (x y : ℝ) : V := (x-answer/2,y-answer/2)
def pt (s t : ℝ) : V := s • diag + t • J diag
def lane (v : ℝ) : Line := ⟨pt (-2) v,diag,(ray answer).unit⟩

variable {x y s t v : ℝ} {A B C : Tile}

theorem dsq : dot diag diag = 1 := (ray answer).unit
theorem along (s t : ℝ) : dot diag (pt s t) = s := by simp [pt,dsq]
theorem across_pt (s t : ℝ) : dot (J diag) (pt s t) = t := by simp [pt,dsq]
theorem roots : 7/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 71/50 := by
  have b := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith only [b,Real.sqrt_nonneg 2]

theorem elbow_pt : elbow answer = pt (-2) (-Real.sqrt 2) := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  ext <;> simp [elbow,answer,pt,diag,J] <;> linarith only [e]

theorem far_pt : rev (elbow answer) = pt 2 (-Real.sqrt 2) := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  ext <;> simp [elbow,answer,pt,diag,J,rev] <;> linarith only [e]

theorem same_line : ray answer = lane (-Real.sqrt 2) := by
  unfold ray lane
  congr 1
  exact elbow_pt

theorem near_grid (n : Near A (pt s t) diag) (g : |v-t|≤1/4) :
    Cross (lane v) A (s+2) := by
  apply near_cross (l:=lane v) n
  · simp [lane,Line.atX,along,dsq]
  · simpa [lane,Line.atX,across_pt] using g

theorem near_foot (n : Near A (loc x (1/2)) ex) : Cross (foot answer) A x := by
  apply near_cross (l:=foot answer) n
  · simp [foot,Line.atX,ex,dot,loc]
    rw [abs_le]
    constructor <;> linarith
  · simp [foot,Line.atX,ex,dot,loc,J]
    rw [abs_le]
    constructor <;> linarith

theorem close_toe (n : Near C (loc (5/2) (1/2)) ex) :
    Box (toe C) (elbow answer) (1/50) := by
  obtain ⟨a,b⟩ := n.pos
  obtain ⟨c,d⟩ := n.dir
  simp [loc,ex,abs_le] at a b c d
  simp [Box,toe,elbow,Tile.point,J,abs_le]
  constructor <;> constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

theorem near_arm (a : Near A (loc (1/2) (1/2)) ex)
    (b : Near B (loc (3/2) (1/2)) ex) (c : Near C (loc (5/2) (1/2)) ex)
    (i : A.fits answer) (j : C.fits answer) (g : Apart A B) (k : Apart B C) :
    Arm answer A B C := by
  have p := c.dir.1
  have q := c.dir.2
  simp [ex] at p q
  exact ⟨near_foot a,near_foot b,near_foot c,i,g,k,j,
    by linarith only [(abs_le.mp p).1],by linarith only [q],by linarith only [(close_toe c).2]⟩

end Gobel
