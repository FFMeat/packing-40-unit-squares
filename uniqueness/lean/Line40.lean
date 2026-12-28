import End40

/-! Equality from the ten original windows. No assumption on angles and no
change of the physical placement. The two arms use reflected coordinates. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {A B C T W X Y Z : Tile} {P : Plan} {u v : V}

theorem west_option (p : Selected P answer) :
    ∃ q, (Paid q ∨ (q = elbow answer ∧ Wall (P (corner 0 0)) (P (corner 0 1)) (P (corner 0 2)))) ∧ ¬(P (mid 0 0)).inner q := by
  obtain ⟨q,h,g⟩ := alternative (A:=P (corner 0 0)) (B:=P (corner 0 1)) (C:=P (corner 0 2))
    ⟨p.val _,p.fits _,p.pos (corner 0 0) (by decide)⟩
    ⟨p.val _,p.fits _,p.pos (corner 0 1) (by decide)⟩
    ⟨p.val _,p.fits _,p.pos (corner 0 2) (by decide)⟩
    (p.apart (corner 0 0) (by decide) (corner 0 1) (by decide) (by decide))
    (p.apart (corner 0 1) (by decide) (corner 0 2) (by decide) (by decide))
  exact ⟨q,g,Rival29.outside (p.val _) (p.val _)
    (p.apart (mid 0 0) (by decide) (corner 0 2) (by decide) (by decide)) h⟩

theorem east_option (p : Selected P answer) :
    ∃ q, (Paid q ∨ (q = elbow answer ∧ Wall (far P 0) (far P 3) (far P 5))) ∧ ¬(P (mid 3 0)).inner (rev q) := by
  obtain ⟨q,h,g⟩ := alternative (A:=far P 0) (B:=far P 3) (C:=far P 5)
    (mirror_ground (p.val _) (p.fits _) (p.pos (corner 2 0) (by decide)))
    (mirror_ground (p.val _) (p.fits _) (p.pos (corner 2 3) (by decide)))
    (mirror_ground (p.val _) (p.fits _) (p.pos (corner 2 5) (by decide)))
    (sw_apart (cw_apart (cw_apart
      (p.apart (corner 2 0) (by decide) (corner 2 3) (by decide) (by decide)))))
    (sw_apart (cw_apart (cw_apart
      (p.apart (corner 2 3) (by decide) (corner 2 5) (by decide) (by decide)))))
  exact ⟨q,g,Rival29.outside (p.val _) (p.val _)
    (p.apart (mid 3 0) (by decide) (corner 2 5) (by decide) (by decide))
    (flip_offer (A:=P (corner 2 5)) h)⟩

def Along (A : Tile) (x : ℝ) : Prop := Axis A.u diag ∧ dot diag A.z = x-2

theorem along_of {x : ℝ} (r : Axis A.u v) (h : On (ray answer) ⟨A.z,v⟩ x) : Along A x := by
  rw [same_line] at h
  have q := on_lane h
  exact ⟨q.1 ▸ r,q.2⟩

theorem lock_row {left right : Prop}
    (w : Loose W (1/2)) (x : Loose X (3/2)) (y : Loose Y (5/2))
    (z : Loose Z (7/2)) (l : Apart W X) (m : Apart X Y) (r : Apart Y Z)
    (p : Paid u ∨ (u = elbow answer ∧ left))
    (q : Paid v ∨ (v = elbow answer ∧ right))
    (a : ¬W.inner u) (b : ¬Z.inner (rev v)) :
    left ∧ right ∧ Along W (1/2) ∧ Along X (3/2) ∧ Along Y (5/2) ∧ Along Z (7/2) := by
  obtain ⟨w',ew,sw⟩ := on_row w x (by left;norm_num) l
  obtain ⟨x',ex',sx⟩ := on_row x y (by left;norm_num) m
  obtain ⟨y',ey',sy⟩ := on_row y z (by left;norm_num) r
  obtain ⟨z',ez,sz⟩ := on_row z y (by right;norm_num) (fun p i j => r p j i)
  have k : Bridge (ray answer) ⟨W.z,w'⟩ ⟨X.z,x'⟩ ⟨Y.z,y'⟩ ⟨Z.z,z'⟩ :=
    ⟨sw.cross,sx.cross,sy.cross,sz.cross,
      fun t i j => l t ((same_open w.1 ew t).mp i) ((same_open x.1 ex' t).mp j),
      fun t i j => m t ((same_open x.1 ex' t).mp i) ((same_open y.1 ey' t).mp j),
      fun t i j => r t ((same_open y.1 ey' t).mp i) ((same_open z.1 ez t).mp j)⟩
  have h₁ : ¬(⟨W.z,w'⟩ : Tile).inner u := fun t => a ((same_open w.1 ew _).mp t)
  have h₂ : ¬(⟨Z.z,z'⟩ : Tile).inner (rev v) := fun t => b ((same_open z.1 ez _).mp t)
  have aa : 0 ≤ west (ray answer) ⟨W.z,w'⟩ ∧
      (west (ray answer) ⟨W.z,w'⟩ ≤ 0 → left) := by
    rcases p with p|⟨rfl,h⟩
    · have h := west_stop sw p h₁
      exact ⟨h.le,fun e => absurd h (not_lt_of_ge e)⟩
    · refine ⟨?_,fun _ => h⟩
      by_contra! bad
      have t := k.w.inner bad (by linarith only [k.w.ticks.2])
      simp only [ray,Line.atX,zero_smul,add_zero] at t
      exact h₁ t
  have bb : east (ray answer) ⟨Z.z,z'⟩ ≤ 4 ∧
      (4 ≤ east (ray answer) ⟨Z.z,z'⟩ → right) := by
    rcases q with q|⟨rfl,h⟩
    · have h := east_stop sz q h₂
      exact ⟨h.le,fun e => absurd h (not_lt_of_ge e)⟩
    · refine ⟨?_,fun _ => h⟩
      by_contra! bad
      have t := k.z.inner (by linarith only [k.z.ticks.1] : west (ray answer) ⟨Z.z,z'⟩ < 4) bad
      rw [← run_answer,diag_length] at t
      exact h₂ t
  obtain ⟨o₁,o₂,o₃,o₄⟩ := k.lock aa.1 bb.1
  exact ⟨aa.2 (by linarith only [bb.1,k.length]), bb.2 (by linarith only [aa.1,k.length]),
    along_of ew o₁, along_of ex' o₂, along_of ey' o₃, along_of ez o₄⟩

theorem ten (p : Selected P answer) :
    Wall (P (corner 0 0)) (P (corner 0 1)) (P (corner 0 2)) ∧
    Wall (far P 0) (far P 3) (far P 5) ∧
    ∀ i : I, Axis (P (mid i 0)).u diag ∧ dot diag (P (mid i 0)).z = h i := by
  obtain ⟨u,b,g⟩ := west_option p
  obtain ⟨v,c,t⟩ := east_option p
  have w := p.row 0
  have x := p.row 1
  have y := p.row 2
  have z := p.row 3
  rw [gh0,show -(3/2:ℝ)+2=1/2 by norm_num] at w
  rw [gh1,show -(1/2:ℝ)+2=3/2 by norm_num] at x
  rw [gh2,show (1/2:ℝ)+2=5/2 by norm_num] at y
  rw [gh3,show (3/2:ℝ)+2=7/2 by norm_num] at z
  have k := lock_row w x y z
    (p.apart (mid 0 0) (by decide) (mid 1 0) (by decide) (by decide))
    (p.apart (mid 1 0) (by decide) (mid 2 0) (by decide) (by decide))
    (p.apart (mid 2 0) (by decide) (mid 3 0) (by decide) (by decide)) b c g t
  refine ⟨k.1,k.2.1,?_⟩
  obtain ⟨a₁,a₂,a₃,a₄⟩ := k.2.2
  intro i
  fin_cases i
  · exact ⟨a₁.1,a₁.2.trans (by norm_num [h])⟩
  · exact ⟨a₂.1,a₂.2.trans (by norm_num [h])⟩
  · exact ⟨a₃.1,a₃.2.trans (by norm_num [h])⟩
  · exact ⟨a₄.1,a₄.2.trans (by norm_num [h])⟩

end Gobel.Equality
#print axioms Gobel.Equality.lock_row
#print axioms Gobel.Equality.ten
