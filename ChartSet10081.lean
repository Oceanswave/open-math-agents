import Form10081x9
import Form10081x55
namespace Cofactor10081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3120580746) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10081^2) : False := by
  apply PowerfulCofactorCharts.exclude 10081 3120580746 101 [(-9919,1800),(-4031,9240)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10081Form9.verified
  · exact Cofactor10081Form55.verified
end Cofactor10081
