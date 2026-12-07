import LinearChartForms
import Form42961x120
namespace Cofactor42961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1187193690) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42961^2) : False := by
  apply PowerfulCofactorCharts.exclude 42961 1187193690 208 [(-14161,40560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42961Form120.verified
end Cofactor42961
