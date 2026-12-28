import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
Four separated points in a square. For each coordinate x the sharp constraint
is x² + r² ≥ 1/2, where r is the half-side. The argument uses the point
closest to an axis and its neighbour across that axis. No packing imports.
-/
noncomputable section
namespace FourPoints
variable {ι : Type} [Fintype ι] {X Y : ι → ℝ} {m r : ℝ}

def sign (x : ℝ) : Bool := decide (0 ≤ x)

def quadrant (X Y : ι → ℝ) (i : ι) := (sign (X i), sign (Y i))

theorem one_side {x y : ℝ} (a : m ≤ |x|) (b : m ≤ |y|) (c : |x| ≤ r) (d : |y| ≤ r)
    (s : sign x = sign y) : |x-y| ≤ r-m := by
  have e : 0 ≤ x ↔ 0 ≤ y := by simpa [sign] using s
  rcases lt_or_ge x 0 with u|u
  · have v := lt_of_not_ge (mt e.mpr u.not_ge)
    rw [abs_of_neg u] at a c
    rw [abs_of_neg v] at b d
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  · have v := e.mp u
    rw [abs_of_nonneg u] at a c
    rw [abs_of_nonneg v] at b d
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]

theorem sq_bound {a b : ℝ} (d : |a| ≤ b) : a^2 ≤ b^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) d _

def Fits (X Y : ι → ℝ) (r : ℝ) :=
  (∀ i, |X i| ≤ r ∧ |Y i| ≤ r) ∧
  ∀ i j, i ≠ j → 1 ≤ (X i-X j)^2 + (Y i-Y j)^2

theorem labels (c : Fintype.card ι = 4) (b : r^2 < 1/2) (p : Fits X Y r) :
    Function.Bijective (quadrant X Y) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [c]⟩
  intro i j e
  by_contra n
  have h : sign (X i) = sign (X j) := congrArg Prod.fst e
  have k : sign (Y i) = sign (Y j) := congrArg Prod.snd e
  have x := sq_bound (one_side (abs_nonneg _) (abs_nonneg _) (p.1 i).1 (p.1 j).1 h)
  have y := sq_bound (one_side (abs_nonneg _) (abs_nonneg _) (p.1 i).2 (p.1 j).2 k)
  linarith only [x,y,p.2 _ _ n,b]

omit [Fintype ι] in
theorem neighbour (p : Fits X Y r) (b : Function.Surjective (quadrant X Y))
    (l : ∀ i, m ≤ |Y i|) (i : ι) (t : |X i| = m) : 1/2 ≤ r^2+m^2 := by
  obtain ⟨j,e⟩ := b (!(sign (X i)), sign (Y i))
  have a : sign (X j) = !(sign (X i)) := congrArg Prod.fst e
  have d : sign (Y i) = sign (Y j) := (congrArg Prod.snd e).symm
  have n : i ≠ j := by
    rintro rfl
    cases g : sign (X i) <;> simp [g] at a
  have u : |X i-X j| ≤ m+r :=
    (abs_sub _ _).trans (add_le_add t.le (p.1 j).1)
  have v := one_side (l i) (l j) (p.1 i).2 (p.1 j).2 d
  linarith only [p.2 _ _ n,sq_bound u,sq_bound v]

theorem sharp (c : Fintype.card ι = 4) (p : Fits X Y r) (i : ι) :
    1/2 ≤ r^2+(X i)^2 ∧ 1/2 ≤ r^2+(Y i)^2 := by
  by_cases k : r^2 < 1/2
  · have q : Fits Y X r := ⟨fun j => (p.1 j).symm,fun a b n =>
      by rw [add_comm]; exact p.2 _ _ n⟩
    obtain ⟨j,_,w⟩ := Finset.exists_min_image Finset.univ
      (fun a => min |X a| |Y a|) ⟨i,Finset.mem_univ _⟩
    let m := min |X j| |Y j|
    have l (a : ι) : m ≤ |X a| ∧ m ≤ |Y a| := le_min_iff.mp (w a (Finset.mem_univ _))
    have t : 1/2 ≤ r^2+m^2 := by
      rcases le_total |X j| |Y j| with e|e
      · exact neighbour p (labels c k p).2 (fun a => (l a).2) j (min_eq_left e).symm
      · exact neighbour q (labels c k q).2 (fun a => (l a).1) j (min_eq_right e).symm
    have h : 0 ≤ m := le_min (abs_nonneg _) (abs_nonneg _)
    constructor
    · rw [← sq_abs (X i)]
      exact t.trans (add_le_add le_rfl (pow_le_pow_left₀ h (l i).1 _))
    · rw [← sq_abs (Y i)]
      exact t.trans (add_le_add le_rfl (pow_le_pow_left₀ h (l i).2 _))
  · constructor <;> linarith only [k,sq_nonneg (X i),sq_nonneg (Y i)]

theorem unit (c : Fintype.card ι = 4) (p : Fits X Y (1/2)) (i : ι) :
    |X i| = 1/2 ∧ |Y i| = 1/2 := by
  have f {a : ℝ} (b : |a| ≤ 1/2) (d : (1:ℝ)/2 ≤ (1/2:ℝ)^2+a^2) : |a| = 1/2 := by
    apply le_antisymm b
    nlinarith only [sq_abs a,d,abs_nonneg a]
  exact ⟨f (p.1 i).1 (sharp c p i).1,f (p.1 i).2 (sharp c p i).2⟩

def px (r m : ℝ) : Fin 4 → ℝ
  | 0 => r | 1 => -m | 2 => -r | _ => m

def py (r m : ℝ) : Fin 4 → ℝ
  | 0 => m | 1 => r | 2 => -m | _ => -r

theorem attain (a : 0 ≤ r) (b : 1/4 ≤ r^2) (c : r^2 ≤ 1/2) :
    ∃ X Y : Fin 4 → ℝ, Fits X Y r ∧ 1/2 = r^2+(Y 0)^2 := by
  let m := Real.sqrt (1/2-r^2)
  have n : 0 ≤ m := Real.sqrt_nonneg _
  have d : m^2 = 1/2-r^2 := Real.sq_sqrt (sub_nonneg.mpr c)
  have t : m ≤ r := by nlinarith only [a,b,d]
  refine ⟨px r m,py r m,⟨?_,?_⟩,show 1/2 = r^2+m^2 by linarith only [d]⟩
  · intro i
    fin_cases i <;> simp [px,py,abs_of_nonneg a,abs_of_nonneg n,t]
  · intro i j e
    fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim | (norm_num [px,py]; linarith only [d])

end FourPoints
#print axioms FourPoints.sharp
#print axioms FourPoints.unit
#print axioms FourPoints.attain
