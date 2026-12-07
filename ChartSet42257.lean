import LinearChartForms
import Form42257x76
namespace Cofactor42257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1200343081) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42257^2) : False := by
  apply PowerfulCofactorCharts.exclude 42257 1200343081 206 [(-30705,29032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42257Form76.verified
end Cofactor42257
