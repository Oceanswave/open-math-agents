import LinearChartForms
import Form44497x64
namespace Cofactor44497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1159713412) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44497^2) : False := by
  apply PowerfulCofactorCharts.exclude 44497 1159713412 211 [(-36305,25728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44497Form64.verified
end Cofactor44497
