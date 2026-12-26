import Sq29.Global.Mirror

/-! Replace the arbitrary tile indices by canonical markers, and choose first
quadrant axes. Data at unused labels are never consulted by the hypotheses. -/
noncomputable section
namespace Sq29.Global
open Sq29.Discrete (Active)

structure Placed (L : ℝ) (A : Active) (F : Label → Tile) : Prop where
  unit : ∀ i, A i = true → (F i).unit
  fits : ∀ i, A i = true → (F i).fits L
  orient : ∀ i, A i = true → first (F i).u
  owns : ∀ i, A i = true → Owns (F i) i
  apart : ∀ i j, A i = true → A j = true → i ≠ j → Apart (F i) (F j)

end Sq29.Global
