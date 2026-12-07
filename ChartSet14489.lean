import LinearChartForms
import Form14489x67
namespace Cofactor14489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2450260315) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14489^2) : False := by
  apply PowerfulCofactorCharts.exclude 14489 2450260315 121 [(-5511,13400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14489Form67.verified
end Cofactor14489
