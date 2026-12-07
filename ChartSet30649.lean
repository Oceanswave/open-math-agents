import LinearChartForms
import Form30649x115
namespace Cofactor30649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1486940629) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30649^2) : False := by
  apply PowerfulCofactorCharts.exclude 30649 1486940629 176 [(-4199,30360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30649Form115.verified
end Cofactor30649
