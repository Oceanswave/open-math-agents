import LinearChartForms
import Form38777x19
import Form38777x109
namespace Cofactor38777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1271125301) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38777^2) : False := by
  apply PowerfulCofactorCharts.exclude 38777 1271125301 197 [(-38055,7448),(-15015,35752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38777Form19.verified
  · exact Cofactor38777Form109.verified
end Cofactor38777
