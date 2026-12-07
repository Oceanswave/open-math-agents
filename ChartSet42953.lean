import LinearChartForms
import Form42953x128
namespace Cofactor42953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1187341096) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42953^2) : False := by
  apply PowerfulCofactorCharts.exclude 42953 1187341096 208 [(-10185,41728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42953Form128.verified
end Cofactor42953
