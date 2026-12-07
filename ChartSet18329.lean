import LinearChartForms
import Form18329x52
namespace Cofactor18329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2094813288) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18329^2) : False := by
  apply PowerfulCofactorCharts.exclude 18329 2094813288 136 [(-12921,13000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18329Form52.verified
end Cofactor18329
