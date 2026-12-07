import LinearChartForms
import Form29273x52
import Form29273x68
namespace Cofactor29273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1533179531) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29273^2) : False := by
  apply PowerfulCofactorCharts.exclude 29273 1533179531 172 [(-23865,16952),(-20025,21352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor29273Form52.verified
  · exact Cofactor29273Form68.verified
end Cofactor29273
