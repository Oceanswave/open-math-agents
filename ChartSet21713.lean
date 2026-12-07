import LinearChartForms
import Form21713x73
namespace Cofactor21713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1871075359) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21713^2) : False := by
  apply PowerfulCofactorCharts.exclude 21713 1871075359 148 [(-11055,18688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21713Form73.verified
end Cofactor21713
