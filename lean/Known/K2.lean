import BoxSearch

/-! Finite check 2: the class with the unused marks 16, 19, 22, 25, 28. -/
namespace Sq29.Forty
theorem known2 : boxes 2 200 #[35184065314815] = true := by native_decide
end Sq29.Forty
