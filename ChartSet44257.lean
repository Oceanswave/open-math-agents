import LinearChartForms
import Form44257x24
namespace Cofactor44257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1163902283) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44257^2) : False := by
  apply PowerfulCofactorCharts.exclude 44257 1163902283 211 [(-43105,10032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44257Form24.verified
end Cofactor44257
