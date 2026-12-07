import LinearChartForms
import Form32689x17
import Form32689x108
namespace Cofactor32689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1424415675) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32689^2) : False := by
  apply PowerfulCofactorCharts.exclude 32689 1424415675 181 [(-32111,6120),(-9361,31320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor32689Form17.verified
  · exact Cofactor32689Form108.verified
end Cofactor32689
