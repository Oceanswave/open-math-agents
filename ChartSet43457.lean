import LinearChartForms
import Form43457x71
namespace Cofactor43457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1178142997) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43457^2) : False := by
  apply PowerfulCofactorCharts.exclude 43457 1178142997 209 [(-33375,27832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43457Form71.verified
end Cofactor43457
