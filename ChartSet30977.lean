import LinearChartForms
import Form30977x1
namespace Cofactor30977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1476425703) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30977^2) : False := by
  apply PowerfulCofactorCharts.exclude 30977 1476425703 177 [(-30975,352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30977Form1.verified
end Cofactor30977
