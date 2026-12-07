import LinearChartForms
import Form39761x119
namespace Cofactor39761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1250066073) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39761^2) : False := by
  apply PowerfulCofactorCharts.exclude 39761 1250066073 200 [(-11439,38080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39761Form119.verified
end Cofactor39761
