import LinearChartForms
import Form37993x128
namespace Cofactor37993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1288552474) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37993^2) : False := by
  apply PowerfulCofactorCharts.exclude 37993 1288552474 195 [(-5225,37632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37993Form128.verified
end Cofactor37993
