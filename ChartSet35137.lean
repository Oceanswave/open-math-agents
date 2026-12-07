import LinearChartForms
import Form35137x96
import Form35137x129
namespace Cofactor35137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1357463149) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35137^2) : False := by
  apply PowerfulCofactorCharts.exclude 35137 1357463149 188 [(-16705,30912),(-1855,35088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35137Form96.verified
  · exact Cofactor35137Form129.verified
end Cofactor35137
