import LinearChartForms
import Form39041x25
namespace Cofactor39041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1265388487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39041^2) : False := by
  apply PowerfulCofactorCharts.exclude 39041 1265388487 198 [(-37791,9800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39041Form25.verified
end Cofactor39041
