import Frames40

/-! Centre separation in both coordinate systems and closed strips for a
known axis. Tiles themselves need not use a canonical choice of first axis. -/
noncomputable section
namespace Gobel.Equality
open Sq29 Wide
variable {F : Board} {A B : Tile} {z w v : V} {j k : Fin 40}

def d2 (z w : V) : ℝ := dot (z-w) (z-w)

theorem d2_cart (z w : V) : d2 z w = (xy z-xy w)^2 + (yy z-yy w)^2 := by
  simp [xy,yy,d2,dot,pow_two]

theorem d2_tilt (z w : V) : d2 z w = (uu z-uu w)^2 + (vv z-vv w)^2 := by
  rw [d2,dot_expand dsq]
  simp only [dot_sub,uu,vv,pow_two]

theorem small {a b : ℝ} (e : a*a+b*b < 1/4) : |a| < 1/2 := by
  rw [abs_lt]
  constructor <;> nlinarith only [e,sq_nonneg b]

theorem disk_inner (a : A.unit) (m : d2 z A.z < 1/4) : A.inner z := by
  rw [d2,dot_expand a] at m
  exact (inner_proj a _).mpr ⟨small m,small (by rw [add_comm]; exact m)⟩

theorem gap (a : A.unit) (b : B.unit) (f : Apart A B) : 1 ≤ d2 A.z B.z := by
  obtain ⟨n,h,g⟩ := axis_separation a b f
  have k := h.elim (fun r => r.norm a) (fun r => r.norm b)
  have i := Rival29.at_least a k
  have j := Rival29.at_least b k
  rw [Separates,dot_sub,dot_comm n B.z,dot_comm n A.z] at g
  have q : dot n (A.z-B.z) ≤ -1 := by
    rw [dot_sub,dot_comm n A.z,dot_comm n B.z]
    linarith only [g,i,j]
  rw [d2,dot_expand k]
  nlinarith only [q,sq_nonneg (dot (J n) (A.z-B.z))]

theorem separate (p : Packing answer F) (d : j ≠ k) :
    1 ≤ d2 (F j).z (F k).z := gap (p.1 j).1 (p.1 k).1 (p.2 _ _ d)

theorem near_same (p : Packing answer F) (d : d2 (F j).z (F k).z < 1) : j = k := by
  by_contra e
  exact d.not_ge (separate p e)

theorem small_gap {a b : ℝ}
    (e : |a| ≤ 3/5) (h : |b| ≤ 3/5) : a^2+b^2 < 1 := by
  have f {x : ℝ} (g : |x| ≤ 3/5) : x^2 ≤ (3/5:ℝ)^2 := by
    rw [← sq_abs]
    gcongr
  linarith only [f e,f h]

theorem same_window (p : Packing answer F) {i : Idx}
    (j₀ : Window (F j).z i) (k₀ : Window (F k).z i) : j = k := by
  apply near_same p
  rw [d2_cart]
  have b := abs_le.mp j₀.1
  have c := abs_le.mp j₀.2
  have d := abs_le.mp k₀.1
  have e := abs_le.mp k₀.2
  unfold xy yy
  apply small_gap <;> rw [abs_le] <;> constructor <;>
    linarith only [b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]

theorem closed_by_axis (a : A.unit) (r : Axis A.u v)
    (x : |dot v (z-A.z)| ≤ 1/2) (y : |dot (J v) (z-A.z)| ≤ 1/2) : A.closed z := by
  apply (closed_proj a _).mpr
  rcases r with rfl|rfl|rfl|rfl <;> (try simp only [J_neg,J_J,neg_dot,abs_neg] at x y) <;> exact ⟨by assumption,by assumption⟩

theorem closed_upright (a : A.unit) (r : Axis A.u ex)
    (x : |xy z-xy A.z| ≤ 1/2) (y : |yy z-yy A.z| ≤ 1/2) : A.closed z := by
  apply closed_by_axis a r
  · simpa [xy] using x
  · simpa [yy,ex,J,dot] using y

theorem closed_diag (a : A.unit) (r : Axis A.u diag)
    (x : |uu z-uu A.z| ≤ 1/2) (y : |vv z-vv A.z| ≤ 1/2) : A.closed z := by
  apply closed_by_axis a r <;> rw [dot_sub] <;> assumption

theorem depths (a : A.unit) (b : A.fits answer) :
    1/2 ≤ xy A.z ∧ xy A.z ≤ answer-1/2 ∧ 1/2 ≤ yy A.z ∧ yy A.z ≤ answer-1/2 := by
  have t := (mass_bound a).1
  obtain ⟨s,r⟩ := fits_iff.mp b
  rw [(width_xy A.u).1] at s
  rw [(width_xy A.u).2] at r
  unfold xy yy
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [t,r,s,le_abs_self A.z.1,le_abs_self A.z.2,
    neg_le_abs A.z.1,neg_le_abs A.z.2]

end Gobel.Equality
#print axioms Gobel.Equality.gap
#print axioms Gobel.Equality.disk_inner
