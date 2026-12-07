import LinearChartForms
import Form34673x113
namespace Cofactor34673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1369546833) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34673^2) : False := by
  apply PowerfulCofactorCharts.exclude 34673 1369546833 187 [(-9135,33448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34673Form113.verified
end Cofactor34673
