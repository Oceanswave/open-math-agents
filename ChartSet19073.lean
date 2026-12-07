import LinearChartForms
import Form19073x92
namespace Cofactor19073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2039976487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19073^2) : False := by
  apply PowerfulCofactorCharts.exclude 19073 2039976487 139 [(-2145,18952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19073Form92.verified
end Cofactor19073
