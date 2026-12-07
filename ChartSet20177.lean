import LinearChartForms
import Form20177x41
namespace Cofactor20177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1964868265) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20177^2) : False := by
  apply PowerfulCofactorCharts.exclude 20177 1964868265 143 [(-16815,11152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20177Form41.verified
end Cofactor20177
