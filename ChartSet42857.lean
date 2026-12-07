import LinearChartForms
import Form42857x104
import Form42857x109
namespace Cofactor42857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1189113536) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42857^2) : False := by
  apply PowerfulCofactorCharts.exclude 42857 1189113536 208 [(-21225,37232),(-19095,38368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor42857Form104.verified
  · exact Cofactor42857Form109.verified
end Cofactor42857
