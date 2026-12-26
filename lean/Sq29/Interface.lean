import Sq29.Separation

namespace Sq29

def AxisSeparation : Prop :=
  ∀ {a b : Tile}, a.unit → b.unit → Apart a b →
    ∃ n : V, (Axis a.u n ∨ Axis b.u n) ∧ Separates a b n

end Sq29
