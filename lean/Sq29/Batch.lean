import Sq29.Search
import Sq29.DiscreteData

/-! Exact finite predicates. A batch shares projections, static rules
and initial boxes but infers nothing from the order of the input. -/
namespace Sq29.Discrete

def source (g : Grid) : Source :=
  ⟨g, marks, g.ray, g.width, g.own, g.ban, g.useNearest, g.nearest⟩

end Sq29.Discrete
