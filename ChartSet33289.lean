import LinearChartForms
import Form33289x117
namespace Cofactor33289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1407248091) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33289^2) : False := by
  apply PowerfulCofactorCharts.exclude 33289 1407248091 183 [(-5911,32760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33289Form117.verified
end Cofactor33289
