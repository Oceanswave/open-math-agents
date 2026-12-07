import LinearChartForms
import Form46649x68
namespace Cofactor46649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1123767002) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46649^2) : False := by
  apply PowerfulCofactorCharts.exclude 46649 1123767002 216 [(-37401,27880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46649Form68.verified
end Cofactor46649
