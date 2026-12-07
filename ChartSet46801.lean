import LinearChartForms
import Form46801x24
import Form46801x80
namespace Cofactor46801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1121332507) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46801^2) : False := by
  apply PowerfulCofactorCharts.exclude 46801 1121332507 217 [(-45649,10320),(-34001,32160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46801Form24.verified
  · exact Cofactor46801Form80.verified
end Cofactor46801
