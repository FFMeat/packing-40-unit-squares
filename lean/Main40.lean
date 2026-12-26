import Full40
import Statement40

/-! # 40 unit squares in the smallest square

`Fits`, in `Statement40.lean`, says that 40 unit squares, each moved and turned freely, fit into `[0,L]²` with disjoint interiors. -/
namespace Packing40

/-- **`4+2√2` is the least side of a square that holds 40 unit squares.** -/
theorem squares_in_squares_40 : IsLeast {L : ℝ | Fits L} (4+2*Real.sqrt 2) :=
  least_iff.mp Sq29.Forty.forty

/-- The same as a criterion for every side. -/
theorem fits_iff_le (L : ℝ) : Fits L ↔ 4+2*Real.sqrt 2 ≤ L :=
  ⟨fun h => squares_in_squares_40.2 h, fun h => squares_in_squares_40.1.mono h⟩

end Packing40
