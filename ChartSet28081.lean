import LinearChartForms
import Form28081x84
namespace Cofactor28081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1576265807) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28081^2) : False := by
  apply PowerfulCofactorCharts.exclude 28081 1576265807 168 [(-13969,24360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28081Form84.verified
end Cofactor28081
