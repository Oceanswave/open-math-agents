import LinearChartForms
import Form28409x53
namespace Cofactor28409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1564109678) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28409^2) : False := by
  apply PowerfulCofactorCharts.exclude 28409 1564109678 169 [(-22791,16960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28409Form53.verified
end Cofactor28409
