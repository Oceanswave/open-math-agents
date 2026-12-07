import LinearChartForms
import Form44953x3
namespace Cofactor44953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1151857393) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44953^2) : False := by
  apply PowerfulCofactorCharts.exclude 44953 1151857393 213 [(-44935,1272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44953Form3.verified
end Cofactor44953
