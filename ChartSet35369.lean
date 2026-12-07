import LinearChartForms
import Form35369x5
import Form35369x20
namespace Cofactor35369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1351520529) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35369^2) : False := by
  apply PowerfulCofactorCharts.exclude 35369 1351520529 189 [(-35319,1880),(-34569,7480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35369Form5.verified
  · exact Cofactor35369Form20.verified
end Cofactor35369
