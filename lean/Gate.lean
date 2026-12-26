import Elbow

noncomputable section
namespace Gobel
open Sq29

def answer : ℝ := 4+2*Real.sqrt 2
def run (L : ℝ) := (L-4)*Real.sqrt 2
def diag : V := (Real.sqrt 2/2,Real.sqrt 2/2)
def ray (L : ℝ) : Line := ⟨elbow L,diag,by
  simp [diag,dot]
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]⟩

def rev (x : V) : V := (-x.2,-x.1)
def flipTile (C : Tile) : Tile := ⟨rev C.z,(C.u.1,-C.u.2)⟩

variable {A B C T : Tile} {L t : ℝ}

theorem diag_length (L : ℝ) : (ray L).atX (run L) = rev (elbow L) := by
  have g := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  ext <;> simp [ray,Line.atX,rev,elbow,diag,run] <;> linear_combination (L/2-2) * g

theorem mirror_toe (C : Tile) : (flipTile C).closed (rev (toe C)) := by
  refine ⟨-(1/2),-(1/2),by norm_num,by norm_num,?_⟩
  ext <;> simp [flipTile,rev,toe,Tile.point,J] <;> ring

theorem mirror_unit (a : C.unit) : (flipTile C).unit := by
  simpa [Tile.unit,flipTile,dot] using a

/- In both endpoint tests, the opposite long face and both short faces
are strictly beyond the tested point. The remaining face is deduced. -/
structure LooksLeft (T C : Tile) : Prop where
  aim : Inclined T.u.1 T.u.2
  across : |dot (J T.u) (toe C - T.z)| < 1/2
  far : dot T.u (toe C - T.z) < 1/2

structure LooksRight (T C : Tile) : Prop where
  aim : Inclined T.u.1 T.u.2
  across : |dot (J T.u) (rev (toe C) - T.z)| < 1/2
  far : -(1/2) < dot T.u (rev (toe C) - T.z)

theorem meets_left (h : Arm L A B C) (w : T.unit) (a : LooksLeft T C)
    (g : Apart T C) : dot T.u (toe C-T.z) ≤ -1/2 := by
  by_contra! b
  apply Rival29.outside w h.c.valid g (toe_closed C)
  exact (inner_proj w _).mpr ⟨abs_lt.mpr ⟨by linarith only [b],a.far⟩,a.across⟩

theorem meets_right (h : Arm L A B C) (w : T.unit) (a : LooksRight T C)
    (g : Apart T (flipTile C)) : 1/2 ≤ dot T.u (rev (toe C)-T.z) := by
  by_contra! b
  apply Rival29.outside w (mirror_unit h.c.valid) g (mirror_toe C)
  exact (inner_proj w _).mpr ⟨abs_lt.mpr ⟨a.far,b⟩,a.across⟩

theorem stops_left (h : Arm L A B C) (w : Cross (ray L) T t)
    (a : LooksLeft T C) (g : Apart T C) :
    0 ≤ west (ray L) T ∧ (west (ray L) T ≤ 0 → toe C = elbow L ∧ C.u = ex) := by
  obtain ⟨p,q⟩ := h.guarantee (n:=T.u) a.aim
  have f := meets_left h w.valid a g
  have k := face_in w.forward
  have r : coord (ray L) T 0 = dot T.u (elbow L - T.z) := by simp [coord,Line.atX,ray]
  rw [dot_sub] at p f r
  constructor
  · exact (incr w.forward).le_iff_le.mp (by linarith only [p,f,k,r])
  intro j
  apply q
  rw [dot_sub]
  linarith only [k,r,f,(incr w.forward).monotone j]

theorem stops_right (h : Arm L A B C) (w : Cross (ray L) T t)
    (a : LooksRight T C) (g : Apart T (flipTile C)) :
    east (ray L) T ≤ run L ∧ (run L ≤ east (ray L) T → toe C = elbow L ∧ C.u = ex) := by
  obtain ⟨p,q⟩ := h.guarantee (n:=(T.u.2,T.u.1))
    ⟨a.aim.ylo,a.aim.yhi,a.aim.xlo,a.aim.xhi⟩
  have f := meets_right h w.valid a g
  have k := face_out w.forward
  have r : coord (ray L) T (run L) = dot T.u (rev (elbow L)-T.z) := by rw [coord,diag_length]
  have s : dot T.u (rev (toe C)-T.z) + dot (T.u.2,T.u.1) (toe C-elbow L) =
      coord (ray L) T (run L) := by rw [r]; simp [dot,rev]; ring
  constructor
  · exact (incr w.forward).le_iff_le.mp (by linarith only [p,f,k,s])
  intro j
  apply q
  linarith only [k,s,f,(incr w.forward).monotone j]

end Gobel
