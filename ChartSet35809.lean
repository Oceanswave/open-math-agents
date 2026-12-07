import LinearChartForms
import Form35809x72
namespace Cofactor35809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1340426604) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35809^2) : False := by
  apply PowerfulCofactorCharts.exclude 35809 1340426604 190 [(-25441,25200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35809Form72.verified
end Cofactor35809
