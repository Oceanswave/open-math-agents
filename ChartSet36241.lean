import LinearChartForms
import Form36241x129
namespace Cofactor36241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1329753226) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36241^2) : False := by
  apply PowerfulCofactorCharts.exclude 36241 1329753226 191 [(-2959,36120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36241Form129.verified
end Cofactor36241
