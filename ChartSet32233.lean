import LinearChartForms
import Form32233x48
namespace Cofactor32233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1437818329) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32233^2) : False := by
  apply PowerfulCofactorCharts.exclude 32233 1437818329 180 [(-27625,16608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32233Form48.verified
end Cofactor32233
