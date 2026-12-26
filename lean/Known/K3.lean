import BoxSearch

/-! Finite check 2: the class with the unused marks 16, 19, 22, 25, 29. -/
namespace Sq29.Forty
theorem known3 : boxes 2 200 #[35183796879359] = true := by native_decide
end Sq29.Forty
