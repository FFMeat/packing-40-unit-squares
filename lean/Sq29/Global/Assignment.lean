import Sq29.Global.Direction
import Sq29.Separation
import Sq29.Discrete
import Sq29.DiscreteData

/-! Canonical axes and nearest marks, without the covering lemma. -/
noncomputable section
namespace Sq29.Global
abbrev Z2 := ℤ × ℤ

def vec (p : Z2) : V := ((p.1 : ℝ), (p.2 : ℝ))
def center (a : Tile) : V := (4000000 : ℝ) • a.z
def board : ℝ := 13656860 / 2000000

theorem wall_box {a : Tile} {L : ℝ} (fit : a.fits L) (hf : first a.u)
    (hL : L ≤ board) :
    |(center a).1| + 2000000 * (a.u.1 + a.u.2) ≤ 13656860 ∧
    |(center a).2| + 2000000 * (a.u.1 + a.u.2) ≤ 13656860 := by
  have h := fits_iff.mp fit
  simp only [width, ex_dot, ey_dot, J, abs_neg, abs_of_nonneg hf.1, abs_of_nonneg hf.2] at h
  unfold board at hL
  simp only [center,Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 4000000 by norm_num)]
  constructor <;> linarith only [h.1,h.2,hL]

def boxNorm (u x : V) := max |dot u x| |dot (J u) x|

theorem inBox_iff {u x : V} {r : ℝ} : InBox u x r ↔ boxNorm u x ≤ r :=
  max_le_iff.symm

theorem axisBox {u v : V} (h : Axis u v) (x : V) : boxNorm v x = boxNorm u x := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [boxNorm,max_comm]

theorem first_axis (u : V) : ∃ v, Axis u v ∧ first v := by
  rcases le_total 0 u.1 with ha | ha <;> rcases le_total 0 u.2 with hb | hb
  · exact ⟨u,.inl rfl,ha,hb⟩
  · exact ⟨J u,.inr (.inr (.inl rfl)),neg_nonneg.mpr hb,ha⟩
  · exact ⟨-J u,.inr (.inr (.inr rfl)),by simpa [J] using hb,neg_nonneg.mpr ha⟩
  · exact ⟨-u,.inr (.inl rfl),neg_nonneg.mpr ha,neg_nonneg.mpr hb⟩

def withAxis (a : Tile) (v : V) : Tile := ⟨a.z,v⟩

theorem fits_axis {a : Tile} {v : V} {L : ℝ} (fit : a.fits L) (h : Axis a.u v) :
    (withAxis a v).fits L := by
  have widths (n : V) : width v n = width a.u n := by
    rcases h with rfl|rfl|rfl|rfl <;> simp [width,J_neg,J_J,dot_neg,add_comm]
  rw [fits_iff]
  simp only [withAxis,widths]
  exact fits_iff.mp fit

theorem inner_axis {a : Tile} {v : V} (ha : a.unit) (h : Axis a.u v) (x : V) :
    (withAxis a v).inner x ↔ a.inner x := by
  rw [inner_proj (a:=withAxis a v) (h.norm ha),inner_proj ha]
  change (|dot v (x-a.z)| < 1/2 ∧ |dot (J v) (x-a.z)| < 1/2) ↔ _
  rw [← max_lt_iff,← max_lt_iff]
  change boxNorm v _ < _ ↔ boxNorm a.u _ < _
  rw [axisBox h]

def marks : List Z2 := [
  (-9716000, -10056000),
  (-5829600, -10056000),
  (-1943200, -10056000),
  (1943200, -10056000),
  (5829600, -10056000),
  (9716000, -10056000),
  (-11659200, -6704000),
  (-7772800, -6704000),
  (-3886400, -6704000),
  (0, -6704000),
  (3886400, -6704000),
  (7772800, -6704000),
  (11659200, -6704000),
  (-9716000, -3352000),
  (-5829600, -3352000),
  (-1943200, -3352000),
  (1943200, -3352000),
  (5829600, -3352000),
  (9716000, -3352000),
  (-11659200, 0),
  (-7772800, 0),
  (-3886400, 0),
  (0, 0),
  (3886400, 0),
  (7772800, 0),
  (11659200, 0),
  (-9716000, 3352000),
  (-5829600, 3352000),
  (-1943200, 3352000),
  (1943200, 3352000),
  (5829600, 3352000),
  (9716000, 3352000),
  (-11659200, 6704000),
  (-7772800, 6704000),
  (-3886400, 6704000),
  (0, 6704000),
  (3886400, 6704000),
  (7772800, 6704000),
  (11659200, 6704000),
  (-9716000, 10056000),
  (-5829600, 10056000),
  (-1943200, 10056000),
  (1943200, 10056000),
  (5829600, 10056000),
  (9716000, 10056000)]

abbrev Label := Fin 45

def point (i : Label) : Z2 := marks.get ⟨i.val, i.isLt⟩

def score (a : Tile) (i : Label) : ℝ := boxNorm a.u (center a - vec (point i))

def Owns (a : Tile) (i : Label) : Prop :=
  score a i ≤ 1946000 ∧ ∀ j : Label, score a i ≤ score a j

def physical (i : Label) : V := ((1:ℝ) / 4000000) • vec (point i)

theorem own_inner {a : Tile} {i : Label} (ha : a.unit) (h : score a i ≤ 1946000) :
    a.inner (physical i) := by
  rw [inner_proj ha]
  obtain ⟨x,y⟩ := inBox_iff.mpr h
  have aux (v : V) (e : |dot v (center a - vec (point i))| ≤ 1946000) :
      |dot v (physical i - a.z)| < 1/2 := by
    rw [center,dot_sub,dot_smul,abs_le] at e
    rw [physical,dot_sub,dot_smul,abs_lt]
    constructor <;> linarith only [e.1,e.2]
  exact ⟨aux _ x,aux _ y⟩


theorem marker_table : ∀ i : Label, Discrete.marks i = point i := by decide +kernel

end Sq29.Global
