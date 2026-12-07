import LinearChartForms
import Form23873x88
namespace Cofactor23873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1756439394) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23873^2) : False := by
  apply PowerfulCofactorCharts.exclude 23873 1756439394 155 [(-8385,22352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23873Form88.verified
end Cofactor23873
