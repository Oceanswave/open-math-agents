import LinearChartForms
import Form23593x92
namespace Cofactor23593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1770308913) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23593^2) : False := by
  apply PowerfulCofactorCharts.exclude 23593 1770308913 154 [(-6665,22632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23593Form92.verified
end Cofactor23593
