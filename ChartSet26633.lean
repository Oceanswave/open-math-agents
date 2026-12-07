import LinearChartForms
import Form26633x8
namespace Cofactor26633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1632893179) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26633^2) : False := by
  apply PowerfulCofactorCharts.exclude 26633 1632893179 164 [(-26505,2608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26633Form8.verified
end Cofactor26633
