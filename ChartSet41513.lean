import LinearChartForms
import Form41513x52
namespace Cofactor41513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1214642356) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41513^2) : False := by
  apply PowerfulCofactorCharts.exclude 41513 1214642356 204 [(-36105,20488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41513Form52.verified
end Cofactor41513
