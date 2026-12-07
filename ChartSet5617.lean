import Form5617x24
import Form5617x39
namespace Cofactor5617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4608591542) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5617^2) : False := by
  apply PowerfulCofactorCharts.exclude 5617 4608591542 75 [(-4465,3408),(-2575,4992)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor5617Form24.verified
  · exact Cofactor5617Form39.verified
end Cofactor5617
