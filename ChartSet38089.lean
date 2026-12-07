import LinearChartForms
import Form38089x8
import Form38089x35
namespace Cofactor38089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1286386441) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38089^2) : False := by
  apply PowerfulCofactorCharts.exclude 38089 1286386441 196 [(-37961,3120),(-35639,13440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38089Form8.verified
  · exact Cofactor38089Form35.verified
end Cofactor38089
