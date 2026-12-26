import Central

noncomputable section
namespace Gobel
open Sq29

variable {P : Plan} {C T : Tile} {p : V}

theorem central_closed {s t : ℝ} (a : |dot diag p-s| ≤ 1/2)
    (b : |dot (J diag) p-t| ≤ 1/2) : (⟨pt s t,diag⟩:Tile).closed p := by
  apply (closed_proj (a:=⟨pt s t,diag⟩) dsq _).mpr
  simpa only [dot_sub,along,across_pt] using And.intro a b

theorem seam_covered (w : p.1+p.2=4-answer) (q : |p.1-p.2| ≤ 1) :
    (ref (mid 0 1)).closed p ∨ (ref (mid 0 2)).closed p := by
  have r : dot diag p = -2 := by
    have t := congrArg (fun x : ℝ => Real.sqrt 2 * x) w
    have g := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    unfold answer at t
    unfold diag dot
    dsimp at t ⊢
    linarith only [g,t]
  have a : |dot diag p-h 0| ≤ 1/2 := by rw [r,gh0]; norm_num
  have l : |dot (J diag) p| ≤ 1 := by
    rw [show dot (J diag) p=-(Real.sqrt 2/2)*(p.1-p.2) by simp [diag,dot,J]; ring,
      abs_mul,abs_neg,abs_of_pos (by positivity : 0<Real.sqrt 2/2)]
    apply (mul_le_of_le_one_right (by positivity : 0≤Real.sqrt 2/2) q).trans
    linarith only [roots.2]
  rcases le_total (dot (J diag) p) 0 with k|k
  · left
    apply central_closed (s:=h 0) (t:=h 1) a
    rw [abs_le,gh1]
    constructor <;> linarith only [k,(abs_le.mp l).1]
  · right
    apply central_closed (s:=h 0) (t:=h 2) a
    rw [abs_le,gh2]
    constructor <;> linarith only [k,(abs_le.mp l).2]

theorem exact_residue (a : Socket C) (r : C.z.1+C.z.2+C.u.1 ≤ 4-answer) :
    C=ref (corner 0 4) := by
  obtain ⟨i,j⟩ := a.near.dir
  simp only [ex,abs_le] at i
  have k : |C.u.2| ≤ 1/100 := by simpa [ex] using j
  have b := a.near.valid
  unfold Tile.unit dot at b
  have g := mul_le_mul_of_nonneg_right k (abs_nonneg C.u.2)
  rw [abs_mul_abs_self] at g
  have v : C.u.1 ≤ 1 := by nlinarith only [b,sq_nonneg C.u.2,i.1]
  have t := mul_nonneg (sub_nonneg.mpr v) (show 0 ≤ C.u.1 by linarith only [i.1])
  have x := a.x
  have y := a.y
  unfold bar mass at x y
  have s : C.u.2=0 := by
    apply abs_eq_zero.mp
    linarith only [r,x,y,le_abs_self C.u.1,t,b,g,abs_nonneg C.u.2]
  have c : C.u.1 = 1 := by nlinarith only [s,b,i.1]
  rw [c,s,abs_zero,abs_one] at x y
  refine tiles ?_ (Prod.ext c s)
  change C.z=loc (3/2) (3/2)
  ext <;> simp only [loc] <;> linarith only [x,y,c,r]

theorem Socket.limit (a : Socket C) (m : Apart C (ref (mid 0 1)))
    (n : Apart C (ref (mid 0 2))) : C=ref (corner 0 4) := by
  apply exact_residue a
  by_contra! b
  obtain ⟨x,y⟩ := a.near.pos
  obtain ⟨u,v⟩ := a.near.dir
  simp [loc,ex,abs_le] at x y u v
  let k := (4-answer-(C.z.1+C.z.2))/C.u.1
  have f : 0 < C.u.1 := by linarith only [u.1]
  have t : 0 ≤ k := div_nonneg (by linarith only [x.2,y.2]) f.le
  have z : k < 1 := (div_lt_iff₀ f).mpr (by linarith only [b])
  have d : |k/2| < 1/2 := abs_lt.mpr
    ⟨by linarith only [t],by linarith only [z]⟩
  let q := C.point (k/2) (k/2)
  have p : C.inner q := ⟨_,_,d,d,rfl⟩
  have r : q.1+q.2=4-answer := by
    have j : k*C.u.1=4-answer-(C.z.1+C.z.2) := div_mul_cancel₀ _ f.ne'
    simp [q,Tile.point,J]
    linarith only [j]
  have g : |q.1-q.2| ≤ 1 := by
    have h : |k*C.u.2|≤1/100 := by
      rw [abs_mul,abs_of_nonneg t]
      exact (mul_le_of_le_one_left (abs_nonneg _) z.le).trans (by simpa [ex] using a.near.dir.2)
    simp only [q,Tile.point,J,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,abs_le]
    constructor <;> linarith only [x.1,x.2,y.1,y.2,(abs_le.mp h).1,(abs_le.mp h).2]
  rcases seam_covered r g with e|e
  · exact Rival29.outside a.near.valid (scene _) m e p
  · exact Rival29.outside a.near.valid (scene _) n e p

theorem Good.sixth (p : Good P) : P (corner 0 4)=ref (corner 0 4) := by
  apply p.socket.limit
  · rw [← p.central]
    exact p.pack.2 _ _ (by decide)
  · rw [← p.central]
    exact p.pack.2 _ _ (by decide)

end Gobel
