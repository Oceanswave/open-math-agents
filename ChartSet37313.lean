import LinearChartForms
import Form37313x8
namespace Cofactor37313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1304160540) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37313^2) : False := by
  apply PowerfulCofactorCharts.exclude 37313 1304160540 194 [(-37185,3088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37313Form8.verified
end Cofactor37313
