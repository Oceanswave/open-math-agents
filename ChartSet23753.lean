import LinearChartForms
import Form23753x43
namespace Cofactor23753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1762350104) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23753^2) : False := by
  apply PowerfulCofactorCharts.exclude 23753 1762350104 155 [(-20055,12728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23753Form43.verified
end Cofactor23753
