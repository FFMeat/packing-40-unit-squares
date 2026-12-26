import EdgeAxes

noncomputable section
namespace Rival29
open Sq29

/- The side labels follow the two rival systems. The corner with the same
   index as a side is its clockwise endpoint. The board is Cartesian. -/
inductive Side where
  | e | f | E | F
  deriving DecidableEq
open Side

def turn (q : Side) (u : V) : V :=
  match q with
  | e => u
  | f => J u
  | E => -u
  | F => -J u

def corner (T : Tile) (q : Side) :=
  T.z + (1/2:ℝ) • turn q (T.u - J T.u)

def Faces (T U : Tile) (q r : Side) :=
  1/2 ≤ dot (turn q T.u) (corner U r - T.z)

def EitherFace (T U : Tile) (q r : Side) :=
  Separates T U (turn q T.u) ∨ Separates U T (turn r U.u)

variable {T U : Tile} {n m u : V} {q r : Side}

theorem turn_axis (q : Side) (u : V) : Axis u (turn q u) := by
  cases q <;> simp [Axis,turn]

theorem turn_unit (q : Side) (a : T.unit) : dot (turn q T.u) (turn q T.u)=1 :=
  (turn_axis q T.u).norm a

theorem corner_closed (U : Tile) (r : Side) : U.closed (corner U r) := by
  cases r
  · refine ⟨1/2,-1/2,by norm_num,by norm_num,?_⟩
    ext <;> simp [Tile.point,corner,turn,J] <;> ring
  · refine ⟨1/2,1/2,by norm_num,by norm_num,?_⟩
    ext <;> simp [Tile.point,corner,turn,J] <;> ring
  · refine ⟨-1/2,1/2,by norm_num,by norm_num,?_⟩
    ext <;> simp [Tile.point,corner,turn,J] <;> ring
  · refine ⟨-1/2,-1/2,by norm_num,by norm_num,?_⟩
    ext <;> simp [Tile.point,corner,turn,J] <;> ring

theorem reciprocal (n u : V) : width n u = width u n := by
  rw [width,width,dot_comm u n,dot_comm u (J n),dot_J,abs_neg]

theorem at_least (a : dot u u=1) (b : dot n n=1) : 1/2 ≤ width u n := by
  have h := dot_expand a n n
  rw [b] at h
  have w : (1:ℝ)^2 ≤ (|dot u n|+|dot (J u) n|)^2 := by
    rw [add_sq,sq_abs,sq_abs]
    linarith only [h,mul_nonneg (abs_nonneg (dot u n)) (abs_nonneg (dot (J u) n))]
  have g := le_of_sq_le_sq w (by positivity)
  rw [width,dot_comm n u,dot_comm n (J u)]
  linarith only [g]

theorem own (a : T.unit) (v : Axis T.u n) : width T.u n=1/2 := by
  unfold Tile.unit at a
  rw [show width T.u n = width T.u T.u from by
    rcases v with rfl|rfl|rfl|rfl <;> simp [width_neg,width_J]]
  simp [width,a]

theorem exposed (a : T.unit) (h : Separates T U (turn q T.u)) (r : Side) :
    Faces T U q r := by
  have m := (abs_le.mp (closed_support (corner_closed U r) (turn q T.u))).1
  rw [Separates,own a (turn_axis _ _),dot_sub] at h
  rw [Faces,dot_sub]
  linarith only [h,m]

theorem outside (a : T.unit) (b : U.unit) (h : Apart T U) {x : V}
    (f : U.closed x) : ¬T.inner x := by
  obtain ⟨n,w,g⟩ := axis_separation a b h
  have k : n ≠ 0 := w.elim (fun v => v.ne a) (fun v => v.ne b)
  intro p
  rw [Separates,dot_sub] at g
  linarith only [(abs_lt.mp (inner_support a p k)).2,(abs_le.mp (closed_support f n)).1,g]

theorem forceCorner (a : T.unit) (b : U.unit) (h : Apart T U)
    (lateral : |dot (J (turn q T.u)) (corner U r - T.z)| < 1/2)
    (far : -(1/2) < dot (turn q T.u) (corner U r - T.z)) :
    Faces T U q r := by
  by_contra bad
  unfold Faces at bad
  have room := abs_lt.mpr ⟨far,lt_of_not_ge bad⟩
  apply outside a b h (corner_closed U r)
  rw [inner_proj a]
  cases q <;> simp only [turn,J_neg,J_J,neg_dot,abs_neg] at room lateral <;>
    first | exact ⟨room,lateral⟩ | exact ⟨lateral,room⟩

theorem reverse_sep (h : Separates T U n) : Separates U T (-n) := by
  rw [Separates,width_neg,width_neg,neg_dot,← dot_neg,neg_sub,add_comm]
  exact h

theorem in_frame (v : Axis u n) (q : Side) : Axis (turn q u) n := by
  cases q <;> simp only [turn,Axis,J_neg,J_J,neg_neg] at * <;> tauto

theorem front (a : T.unit) (b : U.unit) (w : Axis T.u n) (h : Separates T U n)
    (x : -1 < dot (turn q T.u) (U.z-T.z))
    (y : |dot (J (turn q T.u)) (U.z-T.z)| < 1) : Separates T U (turn q T.u) := by
  have g : 1 ≤ dot n (U.z-T.z) := by
    have k := w.norm a
    unfold Separates at h
    linarith only [h,at_least a k,at_least b k]
  rcases in_frame w q with rfl|rfl|rfl|rfl
  · exact h
  · rw [neg_dot] at g
    linarith only [g,x]
  · exact False.elim (not_le_of_gt (abs_lt.mp y).2 g)
  · rw [neg_dot] at g
    linarith only [g,(abs_lt.mp y).1]

theorem forwardChoice (a : T.unit) (b : U.unit) (h : Apart T U)
    (x : -1 < dot (turn q T.u) (U.z-T.z))
    (y : |dot (J (turn q T.u)) (U.z-T.z)| < 1)
    (z : -1 < dot (turn r U.u) (T.z-U.z))
    (w : |dot (J (turn r U.u)) (T.z-U.z)| < 1) :
    EitherFace T U q r := by
  obtain ⟨n,d,g⟩ := axis_separation a b h
  rcases d with d|d
  · exact .inl (front a b d g x y)
  · have k : Axis U.u (-n) := by
      rcases d with rfl|rfl|rfl|rfl <;> simp [Axis]
    exact .inr (front b a k (reverse_sep g) z w)

theorem width_axis (u : V) (h : Axis m n) : width u n=width u m := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [width_J,width_neg]

theorem transfer (a : T.unit) (b : U.unit) (h : Separates T U n)
    (w : Axis T.u n) (v : Axis U.u m) (l : dot n (U.z-T.z) ≤ dot m (U.z-T.z)) :
    Separates U T (-m) := by
  apply reverse_sep
  rw [Separates,own a w,width_axis _ w,reciprocal U.u T.u] at h
  rw [Separates,own b v,width_axis _ v,add_comm]
  exact h.trans l

/-- When both frames see the other centre in the first quadrant, a potential
    third or fourth separating side can be redundant even when it separates. -/
theorem crossChoice (a : T.unit) (b : U.unit) (h : Apart T U)
    (p : 0 ≤ dot T.u (U.z-T.z)) (s : 0 ≤ dot (J U.u) (U.z-T.z))
    (m : 0 ≤ dot (U.u-T.u) (U.z-T.z))
    (k : 0 ≤ dot (J T.u-J U.u) (U.z-T.z)) :
    EitherFace U T E f := by
  rw [sub_dot,sub_nonneg] at m k
  obtain ⟨n,d,g⟩ := axis_separation a b h
  have v := d.elim (fun r => r.norm a) (fun r => r.norm b)
  have g1 : 1 ≤ dot n (U.z-T.z) := by
    unfold Separates at g
    linarith only [g,at_least a v,at_least b v]
  have g' := reverse_sep g
  rcases d with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)
  · exact .inl (transfer a b g (.inl rfl) (.inl rfl) m)
  · rw [neg_dot] at g1; linarith only [p,g1]
  · exact .inr g
  · rw [neg_dot] at g1; linarith only [s,k,g1]
  · exact .inl g'
  · rw [neg_dot] at g1; linarith only [p,m,g1]
  · have tr := transfer b a g' (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      (by rw [neg_dot,neg_dot,← dot_neg,← dot_neg,neg_sub]; exact k)
    rw [neg_neg] at tr
    exact .inr tr
  · rw [neg_dot] at g1; linarith only [s,g1]

end Rival29
