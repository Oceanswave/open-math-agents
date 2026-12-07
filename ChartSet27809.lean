import LinearChartForms
import Form27809x47
namespace Cofactor27809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1586527434) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27809^2) : False := by
  apply PowerfulCofactorCharts.exclude 27809 1586527434 167 [(-23391,15040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27809Form47.verified
end Cofactor27809
