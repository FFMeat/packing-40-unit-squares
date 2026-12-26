import RivalFaces

noncomputable section
namespace Rival29
open Sq29

namespace Line
variable {T U W : Tile} {d n v w x y : V} {X p : ℝ}

structure Before (d : V) (T U : Tile) : Prop where
  fore : 0 ≤ dot d (U.z - T.z)
  side : |dot (J d) (U.z - T.z)| < 1

def Hits (d : V) (X : ℝ) (T : Tile) (n : V) (p : ℝ) :=
  0 < dot d n ∧ |X - dot (J d) T.z - p * dot (J d) n| ≤ dot d n / 2

def Across (d : V) (X : ℝ) (W : Tile) (w : V) :=
  0 < dot d w ∧ 2 * |X - dot (J d) W.z| + |dot (J d) w| ≤ dot d w

def coord (d : V) (X : ℝ) (T : Tile) (n : V) (p : ℝ) :=
  dot d T.z + (p - dot (J d) n * (X - dot (J d) T.z)) / dot d n

theorem bound (e : dot d d = 1) (g : dot n n = 1) : |dot d n| ≤ 1 := by
  have a := dot_expand e n n
  rw [g] at a
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [a,sq_nonneg (dot (J d) n)]

/-- An ordering test that includes points on the closed edges. -/
theorem compare (e : dot d d = 1) (a : T.unit) (b : U.unit)
    (g : Apart T U) (o : Before d T U) (fx : T.closed x) (fy : U.closed y)
    (same : dot (J d) x = dot (J d) y) : dot d x ≤ dot d y := by
  obtain ⟨n,r,s⟩ := axis_separation a b g
  have i : dot n n = 1 := r.elim (fun j => j.norm a) (fun j => j.norm b)
  unfold Separates at s
  have sign : 0 < dot d n := by
    by_contra! bad
    have c := bound (show dot (J d) (J d) = 1 by rw [dot_JJ,e]) i
    have k : dot (J d) n * dot (J d) (U.z - T.z) < 1 := by
      apply lt_of_le_of_lt (le_abs_self _)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) c).trans_lt o.side
    linarith only [dot_expand e n (U.z-T.z),k,mul_nonpos_of_nonpos_of_nonneg bad o.fore,
      s,at_least a i,at_least b i]
  have ord : dot n x ≤ dot n y := by
    rw [dot_sub] at s
    linarith only [(abs_le.mp (closed_support fx n)).2,(abs_le.mp (closed_support fy n)).1,s]
  rw [dot_expand e n x,dot_expand e n y,same] at ord
  exact (mul_le_mul_iff_right₀ sign).mp (le_of_add_le_add_right ord)

/-- The hit test constructs the actual point on the signed face.
    A normal may be any of the four signed axes. -/
theorem cut (e : dot d d = 1) (a : T.unit) (r : Axis T.u n) (b : |p| ≤ 1/2)
    (h : Hits d X T n p) :
    ∃ x, T.closed x ∧ dot (J d) x = X ∧ dot d x = coord d X T n p := by
  let x := coord d X T n p • d + X • J d
  have sx : dot (J d) x = X := by simp [x,e]
  have dx : dot d x = coord d X T n p := by simp [x,e]
  refine ⟨x,?_,sx,dx⟩
  have i := dot_expand e n n
  rw [r.norm a] at i
  have m : dot d n * (dot d x - dot d T.z) =
      p - dot (J d) n * (X - dot (J d) T.z) := by
    rw [dx,coord,add_sub_cancel_left,mul_div_cancel₀ _ (ne_of_gt h.1)]
  have nx : |dot n (x - T.z)| ≤ 1/2 := by
    rw [dot_expand e n (x-T.z),dot_sub,dot_sub,sx,m,sub_add_cancel]
    exact b
  have jx : |dot (J n) (x - T.z)| ≤ 1/2 := by
    have eq : dot d n * dot (J n) (x - T.z) =
        X - dot (J d) T.z - p * dot (J d) n := by
      rw [dot_expand e (J n) (x-T.z),dot_sub,dot_sub,sx,dot_JJ,
        show dot d (J n) = -dot (J d) n by rw [dot_J,neg_neg]]
      linarith only [congrArg (fun z : ℝ => dot (J d) n * z) m,
        congrArg (fun z : ℝ => (X-dot (J d) T.z)*z) i]
    apply (mul_le_mul_iff_right₀ h.1).mp
    rw [← abs_of_pos h.1,← abs_mul]
    rw [eq,abs_of_pos h.1]
    linarith only [h.2]
  rw [closed_proj a]
  rcases r with rfl|rfl|rfl|rfl <;> (try simp only [J_neg,J_J,neg_dot,abs_neg] at nx jx) <;>
    first | exact ⟨nx,jx⟩ | exact ⟨jx,nx⟩

theorem hits_of_across (a : Across d X W w) (b : |p| ≤ 1/2) : Hits d X W w p := by
  refine ⟨a.1,?_⟩
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  linarith only [a.2,mul_le_mul_of_nonneg_right b (abs_nonneg (dot (J d) w))]

theorem through (e : dot d d = 1) (a : T.unit) (b : W.unit) (c : U.unit)
    (l : Apart T W) (r : Apart W U) (lo : Before d T W) (ro : Before d W U)
    (i : Axis T.u n) (j : Axis U.u v) (k : Axis W.u w)
    (f : Hits d X T n (1/2)) (g : Hits d X U v (-1/2)) (m : Across d X W w) :
    1 / dot d w ≤ coord d X U v (-1/2) - coord d X T n (1/2) := by
  obtain ⟨x,bx,hx,dx⟩ := cut e a i (by norm_num) f
  obtain ⟨y,byy,hy,dy⟩ := cut e c j (by norm_num) g
  obtain ⟨s,bs,hs,ds⟩ := cut e b k (p := -1/2) (by norm_num) (hits_of_across m (by norm_num))
  obtain ⟨t,bt,ht,dt⟩ := cut e b k (p := 1/2) (by norm_num) (hits_of_across m (by norm_num))
  have len : dot d t - dot d s = 1 / dot d w := by
    rw [dt,ds,coord,coord]
    ring
  linarith only [compare e a b l lo bx bs (hx.trans hs.symm),
    compare e b c r ro bt byy (ht.trans hy.symm),dx,dy,len]

theorem span (e : dot d d = 1) (a : T.unit) (b : W.unit) (c : U.unit)
    (l : Apart T W) (r : Apart W U) (lo : Before d T W) (ro : Before d W U)
    (i : Axis T.u n) (j : Axis U.u v) (k : Axis W.u w)
    (f : Hits d X T n (1/2)) (g : Hits d X U v (-1/2)) (m : Across d X W w) :
    1 ≤ coord d X U v (-1/2) - coord d X T n (1/2) := by
  apply le_trans _ (through e a b c l r lo ro i j k f g m)
  rw [le_div_iff₀ m.1,one_mul]
  exact (le_abs_self _).trans (bound e (k.norm b))
end Line

end Rival29
