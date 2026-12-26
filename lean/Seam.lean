import Joint

noncomputable section
namespace Gobel
open Sq29

variable {C T : Tile} {t s e : ℝ} {u n v : V}

/-- Both Cartesian components point strictly back into the upright corner. -/
theorem toward (g : |t| ≤ 1/2) :
    let q := pt (-(1/2)) (t/2)
    (-1 ≤ q.1 ∧ q.1 ≤ -(1/10)) ∧ (-1 ≤ q.2 ∧ q.2 ≤ -(1/10)) := by
  have p := mul_le_mul_of_nonneg_right (abs_le.mp g).1 (Real.sqrt_nonneg 2)
  have r := mul_le_mul_of_nonneg_right (abs_le.mp g).2 (Real.sqrt_nonneg 2)
  simp [pt,diag,J]
  constructor <;> constructor <;> linarith only [p,r,roots.1,roots.2]

theorem dot_inward (d : n = ex ∨ n=ey) (c : Close u n)
    (k : |dot u (joint-C.z)|≤1/2) (b : Near C (loc (3/2) (3/2)) ex)
    (f : -1≤v.1 ∧ v.1≤-(1/10)) (g : -1≤v.2 ∧ v.2≤-(1/10))
    (p : 0<e) (q : e<1/10) : |dot u (joint+e • v-C.z)|<1/2 := by
  obtain ⟨x,y⟩ := b.pos
  simp only [loc,abs_le] at x y
  have m : Cone (joint-C.z) := by
    simp only [Cone,abs_le,Prod.fst_sub,Prod.snd_sub,joint,loc]
    constructor <;> constructor <;> linarith only [x.1,x.2,y.1,y.2]
  have a := abs_le.mp (dot_error (r:=1/100) c m)
  have h : 0≤ dot u (joint-C.z) := by
    rcases d with rfl|rfl
    · rw [ex_dot,Prod.fst_sub] at a
      simp only [joint,loc] at a
      simp only [joint,loc]
      linarith only [a.1,x.2]
    · rw [ey_dot,Prod.snd_sub] at a
      simp only [joint,loc] at a
      simp only [joint,loc]
      linarith only [a.1,y.2]
  have a' := abs_le.mp (dot_error (r:=1/100) c (show Cone v by
    exact ⟨abs_le.mpr ⟨f.1,by linarith only [f.2]⟩,abs_le.mpr ⟨g.1,by linarith only [g.2]⟩⟩))
  have h' : -2 < dot u v ∧ dot u v < 0 := by
    rcases d with rfl|rfl
    · rw [ex_dot] at a'
      constructor <;> linarith only [a'.1,a'.2,f.1,f.2]
    · rw [ey_dot] at a'
      constructor <;> linarith only [a'.1,a'.2,g.1,g.2]
  rw [show joint+e • v-C.z = joint-C.z+e • v by simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm],dot_add,dot_smul,abs_lt]
  constructor
  · linarith only [h,mul_lt_mul_of_pos_left h'.1 p,q]
  · linarith only [mul_neg_of_pos_of_neg p h'.2,(abs_le.mp k).2]

theorem Socket.inside (g : Socket C) (k : |t|≤1/2) (p : 0<e) (q : e<1/10) :
    C.inner (joint+e • pt (-(1/2)) (t/2)) := by
  have m := (closed_proj g.near.valid _).mp g.covers
  have a := toward k
  apply (inner_proj g.near.valid _).mpr
  exact ⟨dot_inward (Or.inl rfl) g.near.dir m.1 g.near a.1 a.2 p q,
    dot_inward (Or.inr (show J ex = ey by simp [J,ex,ey])) (close_quarter g.near.dir)
      m.2 g.near a.1 a.2 p q⟩

theorem near_s (n : Near T (pt s t) diag) : |dot diag T.z-s| ≤ 2/100 := by
  have a := dot_error (r:=1/100) n.pos (unit_box dsq)
  rwa [dot_comm T.z,dot_comm (pt _ _),along,show (2:ℝ)*(1/100)=2/100 by ring] at a

theorem seam_stops (g : Socket C) (k : |t|=1/2)
    (m : Near T (pt (-(3/2)) t) diag)
    (a : T.u=diag) (r : dot (J diag) T.z=t) (j : Apart T C) :
    -(3/2) ≤ dot diag T.z := by
  by_contra! bad
  let e := -(3/2)-dot diag T.z
  have p : 0<e := sub_pos.mpr bad
  have q : e<1/10 := by unfold e; linarith only [(abs_le.mp (near_s m)).1]
  refine j _ ((inner_proj m.valid _).mpr ?_) (g.inside k.le p q)
  rw [a,joint_pt,dot_sub,dot_add,dot_smul,along,along,dot_sub,dot_add,
    dot_smul,across_pt,across_pt,r]
  constructor
  · apply abs_lt.mpr
    unfold e at p q ⊢
    constructor <;> linarith only [p,q]
  · rw [show (0:ℝ)+e*(t/2)-t = (e/2-1)*t by ring,abs_mul,k,abs_of_neg (by linarith only [q] : e/2-1<0)]
    linarith only [p]

end Gobel
