import LinearChartForms
import Form24889x108
namespace Cofactor24889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1708308109) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24889^2) : False := by
  apply PowerfulCofactorCharts.exclude 24889 1708308109 158 [(-1561,24840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24889Form108.verified
end Cofactor24889
