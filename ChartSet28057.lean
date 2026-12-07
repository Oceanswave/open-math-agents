import LinearChartForms
import Form28057x61
namespace Cofactor28057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1577164572) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28057^2) : False := by
  apply PowerfulCofactorCharts.exclude 28057 1577164572 168 [(-20615,19032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28057Form61.verified
end Cofactor28057
