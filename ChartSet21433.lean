import LinearChartForms
import Form21433x88
namespace Cofactor21433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1887335860) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21433^2) : False := by
  apply PowerfulCofactorCharts.exclude 21433 1887335860 147 [(-5945,20592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21433Form88.verified
end Cofactor21433
