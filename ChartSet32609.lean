import LinearChartForms
import Form32609x55
namespace Cofactor32609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1426744413) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32609^2) : False := by
  apply PowerfulCofactorCharts.exclude 32609 1426744413 181 [(-26559,18920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32609Form55.verified
end Cofactor32609
