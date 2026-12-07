import LinearChartForms
import Form28001x49
namespace Cofactor28001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1579266683) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28001^2) : False := by
  apply PowerfulCofactorCharts.exclude 28001 1579266683 168 [(-23199,15680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28001Form49.verified
end Cofactor28001
