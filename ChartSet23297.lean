import LinearChartForms
import Form23297x89
namespace Cofactor23297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1785272442) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23297^2) : False := by
  apply PowerfulCofactorCharts.exclude 23297 1785272442 153 [(-7455,22072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23297Form89.verified
end Cofactor23297
