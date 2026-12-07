import LinearChartForms
import Form25121x64
namespace Cofactor25121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1697774027) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25121^2) : False := by
  apply PowerfulCofactorCharts.exclude 25121 1697774027 159 [(-16929,18560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25121Form64.verified
end Cofactor25121
