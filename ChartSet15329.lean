import LinearChartForms
import Form15329x73
namespace Cofactor15329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2359909154) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15329^2) : False := by
  apply PowerfulCofactorCharts.exclude 15329 2359909154 124 [(-4671,14600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15329Form73.verified
end Cofactor15329
