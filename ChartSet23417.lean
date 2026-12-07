import LinearChartForms
import Form23417x64
namespace Cofactor23417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1779168157) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23417^2) : False := by
  apply PowerfulCofactorCharts.exclude 23417 1779168157 154 [(-15225,17792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23417Form64.verified
end Cofactor23417
