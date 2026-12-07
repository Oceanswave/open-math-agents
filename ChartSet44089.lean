import LinearChartForms
import Form44089x85
namespace Cofactor44089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1166857088) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44089^2) : False := by
  apply PowerfulCofactorCharts.exclude 44089 1166857088 210 [(-29639,32640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44089Form85.verified
end Cofactor44089
