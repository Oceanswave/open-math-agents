import Form10057x16
import Form10057x29
namespace Cofactor10057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3125543404) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10057^2) : False := by
  apply PowerfulCofactorCharts.exclude 10057 3125543404 101 [(-9545,3168),(-8375,5568)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10057Form16.verified
  · exact Cofactor10057Form29.verified
end Cofactor10057
