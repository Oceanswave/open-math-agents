import LinearChartForms
import Form14081x25
namespace Cofactor14081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2497365850) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14081^2) : False := by
  apply PowerfulCofactorCharts.exclude 14081 2497365850 119 [(-12831,5800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14081Form25.verified
end Cofactor14081
