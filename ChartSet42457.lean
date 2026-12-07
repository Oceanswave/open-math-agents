import LinearChartForms
import Form42457x29
namespace Cofactor42457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1196570519) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42457^2) : False := by
  apply PowerfulCofactorCharts.exclude 42457 1196570519 207 [(-40775,11832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42457Form29.verified
end Cofactor42457
