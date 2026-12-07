import LinearChartForms
import Form21977x59
namespace Cofactor21977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1856060930) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21977^2) : False := by
  apply PowerfulCofactorCharts.exclude 21977 1856060930 149 [(-15015,16048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21977Form59.verified
end Cofactor21977
