import LinearChartForms
import Form41233x88
namespace Cofactor41233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1220134980) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41233^2) : False := by
  apply PowerfulCofactorCharts.exclude 41233 1220134980 204 [(-25745,32208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41233Form88.verified
end Cofactor41233
