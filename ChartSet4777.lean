import Form4777x4
import Form4777x36
namespace Cofactor4777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5134139604) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4777^2) : False := by
  apply PowerfulCofactorCharts.exclude 4777 5134139604 70 [(-4745,552),(-2185,4248)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor4777Form4.verified
  · exact Cofactor4777Form36.verified
end Cofactor4777
