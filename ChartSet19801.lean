import LinearChartForms
import Form19801x99
namespace Cofactor19801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1989664044) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19801^2) : False := by
  apply PowerfulCofactorCharts.exclude 19801 1989664044 141 [(-199,19800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19801Form99.verified
end Cofactor19801
