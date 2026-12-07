import LinearChartForms
import Form43721x61
namespace Cofactor43721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1173395567) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43721^2) : False := by
  apply PowerfulCofactorCharts.exclude 43721 1173395567 210 [(-36279,24400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43721Form61.verified
end Cofactor43721
