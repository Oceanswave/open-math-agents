import LinearChartForms
import Form20441x29
namespace Cofactor20441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1947913835) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20441^2) : False := by
  apply PowerfulCofactorCharts.exclude 20441 1947913835 143 [(-18759,8120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20441Form29.verified
end Cofactor20441
