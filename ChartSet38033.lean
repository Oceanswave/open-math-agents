import LinearChartForms
import Form38033x28
import Form38033x127
namespace Cofactor38033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1287648853) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38033^2) : False := by
  apply PowerfulCofactorCharts.exclude 38033 1287648853 196 [(-36465,10808),(-5775,37592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38033Form28.verified
  · exact Cofactor38033Form127.verified
end Cofactor38033
