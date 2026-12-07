import LinearChartForms
import Form46681x5
namespace Cofactor46681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1123253379) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46681^2) : False := by
  apply PowerfulCofactorCharts.exclude 46681 1123253379 217 [(-46631,2160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46681Form5.verified
end Cofactor46681
