import LinearChartForms
import Form14089x20
import Form14089x75
namespace Cofactor14089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2496420393) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14089^2) : False := by
  apply PowerfulCofactorCharts.exclude 14089 2496420393 119 [(-13289,4680),(-2839,13800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor14089Form20.verified
  · exact Cofactor14089Form75.verified
end Cofactor14089
