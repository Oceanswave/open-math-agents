import LinearChartForms
import Form28961x20
namespace Cofactor28961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1544171260) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28961^2) : False := by
  apply PowerfulCofactorCharts.exclude 28961 1544171260 171 [(-28161,6760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28961Form20.verified
end Cofactor28961
