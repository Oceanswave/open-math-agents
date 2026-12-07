import LinearChartForms
import Form29033x77
namespace Cofactor29033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1541617239) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29033^2) : False := by
  apply PowerfulCofactorCharts.exclude 29033 1541617239 171 [(-17175,23408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29033Form77.verified
end Cofactor29033
