import LinearChartForms
import Form44417x136
namespace Cofactor44417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1161105510) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44417^2) : False := by
  apply PowerfulCofactorCharts.exclude 44417 1161105510 211 [(-7425,43792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44417Form136.verified
end Cofactor44417
