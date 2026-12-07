import LinearChartForms
import Form34057x36
namespace Cofactor34057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1386011737) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34057^2) : False := by
  apply PowerfulCofactorCharts.exclude 34057 1386011737 185 [(-31465,13032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34057Form36.verified
end Cofactor34057
