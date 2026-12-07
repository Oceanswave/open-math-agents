import LinearChartForms
import Form20921x40
namespace Cofactor20921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1918004145) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20921^2) : False := by
  apply PowerfulCofactorCharts.exclude 20921 1918004145 145 [(-17721,11120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20921Form40.verified
end Cofactor20921
