import LinearChartForms
import Form32441x20
namespace Cofactor32441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1431665894) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32441^2) : False := by
  apply PowerfulCofactorCharts.exclude 32441 1431665894 181 [(-31641,7160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32441Form20.verified
end Cofactor32441
