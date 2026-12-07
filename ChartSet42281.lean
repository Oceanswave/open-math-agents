import LinearChartForms
import Form42281x16
namespace Cofactor42281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1199888803) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42281^2) : False := by
  apply PowerfulCofactorCharts.exclude 42281 1199888803 206 [(-41769,6560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42281Form16.verified
end Cofactor42281
