import LinearChartForms
import Form39113x112
namespace Cofactor39113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1263835109) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39113^2) : False := by
  apply PowerfulCofactorCharts.exclude 39113 1263835109 198 [(-14025,36512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39113Form112.verified
end Cofactor39113
