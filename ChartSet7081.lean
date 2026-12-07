import Form7081x5
import Form7081x59
namespace Cofactor7081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3949190693) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7081^2) : False := by
  apply PowerfulCofactorCharts.exclude 7081 3949190693 85 [(-7031,840),(-119,7080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor7081Form5.verified
  · exact Cofactor7081Form59.verified
end Cofactor7081
