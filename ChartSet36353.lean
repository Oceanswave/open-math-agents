import LinearChartForms
import Form36353x92
namespace Cofactor36353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1327020596) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36353^2) : False := by
  apply PowerfulCofactorCharts.exclude 36353 1327020596 191 [(-19425,30728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36353Form92.verified
end Cofactor36353
