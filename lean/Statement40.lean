import Finish
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FunProp

/-! # The statement for 40 squares

The first four definitions are the whole problem: the unit square turned by any real angle and moved anywhere, the board
`[0,L]²`, and 40 such squares in the board whose interiors (the usual interior of a set in the plane) are disjoint in pairs.
The rest shows that this is the same as `Packing` for the tiles with centre and axis that the proof works with. -/
noncomputable section
namespace Packing40

open Set Sq29

/-- Turn the point `x` by the angle `θ` about the origin, then move it by `o`. -/
def place (o : ℝ × ℝ) (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (o.1 + x.1 * Real.cos θ - x.2 * Real.sin θ,
   o.2 + x.1 * Real.sin θ + x.2 * Real.cos θ)

/-- The closed unit square with a corner at `o`, turned by `θ`. -/
def square (o : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) := place o θ '' (Icc 0 1 ×ˢ Icc 0 1)

/-- The closed square of side `L`. -/
def board (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 L

/-- 40 unit squares fit into the square of side `L`. Every square has its own position and its own angle. -/
def Fits (L : ℝ) : Prop :=
  ∃ (o : Fin 40 → ℝ × ℝ) (θ : Fin 40 → ℝ),
    (∀ i, square (o i) (θ i) ⊆ board L) ∧
    ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i))) (interior (square (o j) (θ j)))

/-! ### The interior of a turned square -/

def undo (o : ℝ × ℝ) (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1-o.1) * Real.cos θ + (x.2-o.2) * Real.sin θ,
   (x.2-o.2) * Real.cos θ - (x.1-o.1) * Real.sin θ)

def chart (o : ℝ × ℝ) (θ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := place o θ
  invFun := undo o θ
  left_inv := by
    intro x
    ext <;> simp only [undo,place]
    · linear_combination x.1 * Real.sin_sq_add_cos_sq θ
    · linear_combination x.2 * Real.sin_sq_add_cos_sq θ
  right_inv := by
    intro x
    ext <;> simp only [undo,place]
    · linear_combination (x.1-o.1) * Real.sin_sq_add_cos_sq θ
    · linear_combination (x.2-o.2) * Real.sin_sq_add_cos_sq θ
  continuous_toFun := by unfold place; fun_prop
  continuous_invFun := by unfold undo; fun_prop

theorem interior_square (o : ℝ × ℝ) (θ : ℝ) :
    interior (square o θ) = place o θ '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
  change interior (chart o θ '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) =
    chart o θ '' (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
  rw [← Homeomorph.image_interior,interior_prod_eq,interior_Icc]

/-! ### The same square as a tile with centre and axis, the board moved to the origin -/

def axis (θ : ℝ) : V := (Real.cos θ, Real.sin θ)
def shift (L : ℝ) : V := (L/2,L/2)
def model (L : ℝ) (o : ℝ × ℝ) (θ : ℝ) : Tile :=
  ⟨place o θ (1/2,1/2) - shift L, axis θ⟩

theorem model_unit (L : ℝ) (o : ℝ × ℝ) (θ : ℝ) : (model L o θ).unit := by
  simp only [Tile.unit,model,axis,dot]
  linarith only [Real.sin_sq_add_cos_sq θ]

theorem realize_axis {u : V} (h : dot u u = 1) : ∃ θ, axis θ = u := by
  unfold dot at h
  have h₁ : -1 ≤ u.1 := by nlinarith [sq_nonneg u.2, sq_nonneg (u.1+1)]
  have h₂ : u.1 ≤ 1 := by nlinarith [sq_nonneg u.2, sq_nonneg (u.1-1)]
  have hc := Real.cos_arccos h₁ h₂
  have hs : Real.sin (Real.arccos u.1) = |u.2| := by
    rw [Real.sin_arccos, show 1-u.1^2 = u.2^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 u.2 with hy|hy
  · exact ⟨Real.arccos u.1,Prod.ext hc (hs.trans (abs_of_nonneg hy))⟩
  · refine ⟨-Real.arccos u.1,Prod.ext ?_ ?_⟩
    · simpa [axis] using hc
    · simp [axis,hs,abs_of_nonpos hy]

theorem model_surjective (L : ℝ) {a : Tile} (h : a.unit) :
    ∃ o θ, model L o θ = a := by
  obtain ⟨θ,hθ⟩ := realize_axis h
  let o := a.z + shift L - place 0 θ (1/2,1/2)
  have ho : place o θ (1/2,1/2) - shift L = a.z := by
    ext <;> simp [o,place] <;> ring
  refine ⟨o,θ,?_⟩
  unfold model
  rw [ho,hθ]

theorem param (L : ℝ) (o : ℝ × ℝ) (θ r s : ℝ) :
    (model L o θ).point r s = place o θ (r+1/2,s+1/2) - shift L := by
  ext <;> simp [Tile.point,model,axis,J,place] <;> ring

theorem image_iff (L : ℝ) (o : ℝ × ℝ) (θ : ℝ) (p : V) (S : Set ℝ) :
    p + shift L ∈ place o θ '' (S ×ˢ S) ↔
    ∃ r s : ℝ, r+1/2 ∈ S ∧ s+1/2 ∈ S ∧ (model L o θ).point r s = p := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩
    refine ⟨x-1/2,y-1/2,by simpa using hx,by simpa using hy,?_⟩
    rw [param,sub_add_cancel,sub_add_cancel,he,add_sub_cancel_right]
  · rintro ⟨r,s,hr,hs,he⟩
    rw [param] at he
    exact ⟨(r+1/2,s+1/2),⟨hr,hs⟩,sub_eq_iff_eq_add.mp he⟩

theorem mem_square (L : ℝ) (o : ℝ × ℝ) (θ : ℝ) (p : V) :
    p + shift L ∈ square o θ ↔ (model L o θ).closed p := by
  have eq (a : ℝ) : a+1/2 ∈ Icc (0:ℝ) 1 ↔ |a| ≤ 1/2 := by
    rw [mem_Icc,abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [square,image_iff]
  simp only [eq,Tile.closed]

theorem mem_interior (L : ℝ) (o : ℝ × ℝ) (θ : ℝ) (p : V) :
    p + shift L ∈ interior (square o θ) ↔ (model L o θ).inner p := by
  have eq (a : ℝ) : a+1/2 ∈ Ioo (0:ℝ) 1 ↔ |a| < 1/2 := by
    rw [mem_Ioo,abs_lt]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [interior_square,image_iff]
  simp only [eq,Tile.inner]

theorem mem_board (L : ℝ) (p : V) :
    p + shift L ∈ board L ↔ |p.1| ≤ L/2 ∧ |p.2| ≤ L/2 := by
  simp only [board,shift,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add,abs_le]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem packing_iff (L : ℝ) (o : Fin 40 → ℝ × ℝ) (θ : Fin 40 → ℝ) :
    ((∀ i, square (o i) (θ i) ⊆ board L) ∧
      ∀ i j, i ≠ j → Disjoint (interior (square (o i) (θ i)))
        (interior (square (o j) (θ j)))) ↔ Packing L (fun i => model L (o i) (θ i)) := by
  constructor
  · rintro ⟨wall,pair⟩
    refine ⟨fun i => ⟨model_unit _ _ _,?_⟩,?_⟩
    · intro p hp
      exact (mem_board L p).mp (wall i ((mem_square L _ _ p).mpr hp))
    · intro i j hij p hi hj
      exact Set.disjoint_left.mp (pair i j hij)
        ((mem_interior L _ _ p).mpr hi) ((mem_interior L _ _ p).mpr hj)
  · rintro ⟨wall,pair⟩
    constructor
    · intro i p hp
      have h := (mem_square L (o i) (θ i) (p-shift L)).mp (by simpa using hp)
      simpa using (mem_board L _).mpr ((wall i).2 _ h)
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro p hi hj
      exact pair i j hij (p-shift L)
        ((mem_interior L _ _ _).mp (by simpa using hi))
        ((mem_interior L _ _ _).mp (by simpa using hj))

/-- The statement in corners and angles is the one that the proof uses. -/
theorem fits_iff (L : ℝ) : Fits L ↔ ∃ T : Fin 40 → Tile, Packing L T := by
  constructor
  · rintro ⟨o,θ,h⟩
    exact ⟨_,(packing_iff L o θ).mp h⟩
  · rintro ⟨F,hF⟩
    choose o θ he using fun i => model_surjective L (hF.1 i).1
    refine ⟨o,θ,(packing_iff L o θ).mpr ?_⟩
    rw [show (fun i => model L (o i) (θ i)) = F from funext he]
    exact hF

/-! ### The result -/

/-- A larger board holds them too. -/
theorem Fits.mono {L M : ℝ} (h : L ≤ M) : Fits L → Fits M := by
  rintro ⟨o,θ,wall,pair⟩
  exact ⟨o,θ,fun i => (wall i).trans (prod_mono (Icc_subset_Icc_right h) (Icc_subset_Icc_right h)),pair⟩

theorem least_iff {s : ℝ} : IsLeast {L : ℝ | ∃ T : Fin 40 → Tile, Packing L T} s ↔ IsLeast {L : ℝ | Fits L} s := by
  rw [show {L : ℝ | Fits L} = {L : ℝ | ∃ T : Fin 40 → Tile, Packing L T} from Set.ext fits_iff]

/-- **If the finite checks hold, `4+2√2` is the least side.** The three hypotheses are equations between Booleans, decided by a
computation: the search closes for the groups `bs`, it ends in the ten boxes for the four classes of the known packing, and
every set of five unused marks is settled by a group or is one of these four. No axiom of a computation is used here. -/
theorem least_if_checked {bs : List Forty.Batch} (groups : ∀ b ∈ bs, b.ok = true)
    (packing : ∀ h ∈ Forty.known, Forty.boxes 2 200 #[Forty.full ^^^ h] = true)
    (cover : Forty.avoid Forty.known 5 45 (Forty.allImages bs) 0 = true) :
    IsLeast {L : ℝ | Fits L} (4+2*Real.sqrt 2) :=
  least_iff.mp (Forty.least groups packing cover)

/-- The packing of Göbel: 40 unit squares fit into the square of side `4+2√2`. No finite check is needed for this half. -/
theorem fits_gobel : Fits (4+2*Real.sqrt 2) := by
  obtain ⟨T,P,-⟩ := Gobel.Wide.forty.1
  exact (fits_iff _).mpr ⟨T,P⟩

end Packing40
