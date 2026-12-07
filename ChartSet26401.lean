import LinearChartForms
import Form26401x60
import Form26401x105
namespace Cofactor26401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1642445306) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26401^2) : False := by
  apply PowerfulCofactorCharts.exclude 26401 1642445306 163 [(-19201,18120),(-4351,26040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor26401Form60.verified
  · exact Cofactor26401Form105.verified
end Cofactor26401
