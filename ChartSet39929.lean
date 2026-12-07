import LinearChartForms
import Form39929x100
namespace Cofactor39929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1246557201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39929^2) : False := by
  apply PowerfulCofactorCharts.exclude 39929 1246557201 200 [(-19929,34600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39929Form100.verified
end Cofactor39929
