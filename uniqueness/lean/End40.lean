import WideResult
import Rim

/-! Equality at an arm of three tiles. A non-upright final tile gives strictly
more than one unit on every probe. Thus the original strict test still applies.
Only the upright case needs a separate equality analysis. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {A B C : Tile} {t : ℝ}

theorem nonnegative (a : Flat A (1/2) answer) (l : 1/2 ≤ t) (r : t ≤ 9/10) :
    0 ≤ west (rail t) A := by
  by_contra! bad
  obtain ⟨x,k,m⟩ := exists_between bad
  have w := a.level l r
  obtain ⟨u,v,g,j,e⟩ := w.inner k (by linarith only [m,w.ticks.2])
  have z := (abs_le.mp (a.fit _ ⟨u,v,g.le,j.le,e⟩).1).1
  simp [Line.atX,rail,loc,ex] at z
  linarith only [z,m]

theorem last_exit (h : End answer A B C) (l : 1/2 ≤ t) (r : t ≤ 9/10) :
    3 ≤ east (rail t) C ∧ (east (rail t) C ≤ 3 → C.u = ex) := by
  have a := h.a.level l r
  have b := h.b.level l r
  have c := h.c.level l r
  have k : 2 ≤ west (rail t) C := by
    linarith only [nonnegative h.a l r,a.cost,b.cost,
      a.ordered b h.ab (by norm_num),b.ordered c h.bc (by norm_num)]
  exact ⟨by linarith only [k,c.cost],fun e => (c.fixed (by linarith only [e,k])).1⟩

theorem strict_project (h : End answer A B C) (m : C.u ≠ ex)
    (l : 1/2 ≤ t) (r : t ≤ 9/10) :
    0 < C.u.1*((toe C).1-(elbow answer).1)+C.u.2*((toe C).2-(elbow answer).2+(1-t)) := by
  have c := h.c.level l r
  have w : 3 < east (rail t) C := lt_of_not_ge fun e => m ((last_exit h l r).2 e)
  have v := (incr c.forward) w
  rw [face_out c.forward] at v
  have u := c.valid
  unfold Tile.unit dot at u
  simp [coord,dot,Line.atX,rail,loc,ex,elbow,toe,Tile.point,J] at v ⊢
  linarith only [v,u]

theorem upright_or_paid (h : End answer A B C) :
    Paid (toe C) ∨ (toe C = elbow answer ∧ C.u = ex) := by
  let x := (toe C).1-(elbow answer).1
  let y := (toe C).2-(elbow answer).2
  have i := h.c.valid
  have r : C.u.1 - 1 ≤ y := by
    have j := (abs_le.mp (h.c.fit (C.point (1/2) (-(1/2)))
      ⟨1/2,-(1/2),by norm_num,by norm_num,rfl⟩).2).1
    simp [y,elbow,toe,Tile.point,J] at j ⊢
    linarith only [j]
  have g : C.u.1+C.u.2 - 1 ≤ y := by
    have j := (abs_le.mp (h.c.fit (C.point (-(1/2)) (-(1/2)))
      ⟨-(1/2),-(1/2),by norm_num,by norm_num,rfl⟩).2).1
    simp [y,elbow,toe,Tile.point,J] at j ⊢
    linarith only [j]
  have bounds : x ≤ 11/100 ∧ y ≤ 11/100 := by
    obtain ⟨m,n⟩ := h.c.pos
    simp only [loc,abs_le] at m n
    constructor <;> simp [x,y,elbow,toe,Tile.point,J] <;>
      linarith only [m.2,n.2,(abs_le.mp (unit_box i).1).2,
        (abs_le.mp h.c.narrow).1,(abs_le.mp h.c.narrow).2]
  by_cases u : C.u = ex
  · have hy : 0 ≤ y := by simpa [u,ex] using r
    have hx : 0 ≤ x := by
      have c := h.c.level (t:=1/2) le_rfl (by norm_num)
      have k := (incr c.forward).monotone (last_exit h le_rfl (by norm_num)).1
      rw [face_out c.forward] at k
      simp [x,coord,Line.atX,rail,loc,elbow,toe,Tile.point,u,J,ex,dot] at k ⊢
      linarith only [k]
    rcases hx.eq_or_lt with a|a
    · rcases hy.eq_or_lt with b|b
      · exact Or.inr ⟨Prod.ext (sub_eq_zero.mp a.symm) (sub_eq_zero.mp b.symm),u⟩
      · refine Or.inl ⟨by linarith only [hx],bounds.1,by linarith only [hy],bounds.2,?_⟩
        intro m n h₁ _ h₂ _
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx) (mul_pos (by linarith) b)
    · refine Or.inl ⟨by linarith only [hx],bounds.1,by linarith only [hy],bounds.2,?_⟩
      intro m n h₁ _ h₂ _
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) a) (mul_nonneg (by linarith) hy)
  · exact .inl (margin i h.c.ahead h.c.narrow r g bounds.1 bounds.2
      (strict_project h u le_rfl (by norm_num)) (strict_project h u (by norm_num) le_rfl))

theorem to_arm (h : End answer A B C) (e : toe C = elbow answer ∧ C.u = ex) :
    ArmLock answer A B C := by
  have eq : rail (3/4) = foot answer := by simp [rail,foot,loc,neg_div]
  have f {T : Tile} {s : ℝ} (a : Flat T s answer) : Cross (foot answer) T s :=
    eq ▸ a.level (t:=3/4) (by norm_num) (by norm_num)
  have k : Arm answer A B C :=
    ⟨f h.a,f h.b,f h.c,h.a.fit,h.ab,h.bc,h.c.fit,by norm_num [e.2,ex],
      by norm_num [e.2,ex],by norm_num [e.1]⟩
  exact ArmLock.from_arm k e

structure Wall (A B C : Tile) : Prop where
  a : Axis A.u ex
  b : Axis B.u ex
  c : Axis C.u ex
  ax : A.z.1 = 1/2-answer/2
  bx : B.z.1 = 3/2-answer/2
  cz : C.z = loc (5/2) (1/2)

theorem alternative (a : Ground A (1/2) answer) (b : Ground B (3/2) answer)
    (c : Ground C (5/2) answer) (j : Apart A B) (k : Apart B C) :
    ∃ q, C.closed q ∧ (Paid q ∨ (q = elbow answer ∧ Wall A B C)) := by
  obtain ⟨u,e,s⟩ := pick_flat a.1 a.2.1 le_rfl a.2.2
  obtain ⟨v,f,t⟩ := pick_flat b.1 b.2.1 le_rfl b.2.2
  obtain ⟨w,g,r⟩ := pick_flat c.1 c.2.1 le_rfl c.2.2
  have h : End answer ⟨A.z,u⟩ ⟨B.z,v⟩ ⟨C.z,w⟩ :=
    ⟨s,t,r,fun y m n => j y ((same_open a.1 e _).mp m) ((same_open b.1 f _).mp n),
      fun y m n => k y ((same_open b.1 f _).mp m) ((same_open c.1 g _).mp n)⟩
  refine ⟨toe ⟨C.z,w⟩,(same_box c.1 g _).mp (toe_closed _),?_⟩
  rcases upright_or_paid h with z|z
  · exact .inl z
  · have m := to_arm h z
    exact .inr ⟨z.1,m.au ▸ e,m.bu ▸ f,m.cu ▸ g,m.ax,m.bx,m.cz⟩

end Gobel.Equality
#print axioms Gobel.Equality.upright_or_paid
#print axioms Gobel.Equality.alternative
