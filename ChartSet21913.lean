import LinearChartForms
import Form21913x3
import Form21913x67
namespace Cofactor21913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1859673097) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21913^2) : False := by
  apply PowerfulCofactorCharts.exclude 21913 1859673097 149 [(-21895,888),(-12935,17688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor21913Form3.verified
  · exact Cofactor21913Form67.verified
end Cofactor21913
