import LinearChartForms
import Form14929x23
namespace Cofactor14929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2401876588) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14929^2) : False := by
  apply PowerfulCofactorCharts.exclude 14929 2401876588 123 [(-13871,5520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14929Form23.verified
end Cofactor14929
