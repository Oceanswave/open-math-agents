import LinearChartForms
import Form28033x12
import Form28033x103
namespace Cofactor28033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1578064619) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28033^2) : False := by
  apply PowerfulCofactorCharts.exclude 28033 1578064619 168 [(-27745,4008),(-6815,27192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor28033Form12.verified
  · exact Cofactor28033Form103.verified
end Cofactor28033
