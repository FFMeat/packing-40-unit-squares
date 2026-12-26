import Outer
import Strip

noncomputable section
namespace Gobel
open Sq29

variable {P : Plan} {C A : Tile} {r : ℝ} {v w : V}

theorem cw_four (A : Tile) : cwT (cwT (cwT (cwT A))) = A := by simp [cwT,cw]

theorem Good.upright (g : Good P) : ArmLock answer
    (swT (P (corner 0 0))) (swT (P (corner 0 3))) (swT (P (corner 0 5))) := by
  have h := (g.rotate.rotate.ten.equality le_rfl).2.2.1
  change ArmLock answer (swT (cwT (cwT (cwT (cwT (P (corner 0 0)))))))
    (swT (cwT (cwT (cwT (cwT (P (corner 0 3)))))))
    (swT (cwT (cwT (cwT (cwT (P (corner 0 5))))))) at h
  rw [cw_four,cw_four,cw_four] at h
  exact h

structure Socket (C : Tile) : Prop where
  near : Near C (loc (3/2) (3/2)) ex
  x : bar + mass C.u/2 ≤ C.z.1
  y : bar + mass C.u/2 ≤ C.z.2

theorem Good.socket (g : Good P) : Socket (P (corner 0 4)) := by
  have a := g.at_ref (corner 0 0)
  have m := g.at_ref (corner 0 4)
  refine ⟨m,?_,cant_pass g.arm g.bottom a (g.at_ref (corner 0 1))
    (g.pack.1 _).2 m (g.pack.2 _ _ (by decide)) (g.pack.2 _ _ (by decide))
    (g.pack.2 _ _ (by decide))⟩
  have k := cant_pass g.flipped g.upright (sw_near a) (sw_near (g.at_ref (corner 0 3)))
    (sw_fits (g.pack.1 _).2) (sw_near m)
    (sw_apart (g.pack.2 _ _ (by decide))) (sw_apart (g.pack.2 _ _ (by decide)))
    (sw_apart (g.pack.2 _ _ (by decide)))
  simpa only [swT,sw,mass,abs_neg] using k

theorem mass_cost (a : |w.1|≤1-mass v/2) (b : |w.2|≤1-mass v/2) :
    |dot v w| ≤ 1/2 := by
  have i := mul_le_mul_of_nonneg_left a (abs_nonneg v.1)
  have j := mul_le_mul_of_nonneg_left b (abs_nonneg v.2)
  have k := sq_nonneg (mass v-1)
  unfold dot
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  unfold mass at i j k
  linarith only [i,j,k]

theorem Socket.covers (g : Socket C) : C.closed joint := by
  obtain ⟨m,n⟩ := g.near.pos
  simp only [loc,abs_le] at m n
  have x : |(joint-C.z).1| ≤ 1-mass C.u/2 := by
    rw [abs_of_nonneg (by simp only [Prod.fst_sub,joint,loc]; linarith only [m.2])]
    simp only [Prod.fst_sub,joint,loc]
    have e := g.x
    unfold bar at e
    linarith only [e]
  have y : |(joint-C.z).2| ≤ 1-mass C.u/2 := by
    rw [abs_of_nonneg (by simp only [Prod.snd_sub,joint,loc]; linarith only [n.2])]
    simp only [Prod.snd_sub,joint,loc]
    have e := g.y
    unfold bar at e
    linarith only [e]
  apply (closed_proj g.near.valid _).mpr
  refine ⟨mass_cost x y,?_⟩
  have t : mass (J C.u) = mass C.u := by simp [mass,J,add_comm]
  exact mass_cost (by rw [t]; exact x) (by rw [t]; exact y)

theorem joint_pt : joint = pt (-2) 0 := by
  ext <;> simp [joint,loc,pt,diag,answer] <;> ring

end Gobel
