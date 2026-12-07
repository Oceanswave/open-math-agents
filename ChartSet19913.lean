import LinearChartForms
import Form19913x92
namespace Cofactor19913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1982196501) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19913^2) : False := by
  apply PowerfulCofactorCharts.exclude 19913 1982196501 142 [(-2985,19688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19913Form92.verified
end Cofactor19913
