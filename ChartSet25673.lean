import LinearChartForms
import Form25673x32
namespace Cofactor25673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1673349868) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25673^2) : False := by
  apply PowerfulCofactorCharts.exclude 25673 1673349868 161 [(-23625,10048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25673Form32.verified
end Cofactor25673
