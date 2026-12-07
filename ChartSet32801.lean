import LinearChartForms
import Form32801x100
namespace Cofactor32801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1421171353) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32801^2) : False := by
  apply PowerfulCofactorCharts.exclude 32801 1421171353 182 [(-12801,30200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32801Form100.verified
end Cofactor32801
