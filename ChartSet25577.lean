import LinearChartForms
import Form25577x101
namespace Cofactor25577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1677534390) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25577^2) : False := by
  apply PowerfulCofactorCharts.exclude 25577 1677534390 160 [(-5175,25048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25577Form101.verified
end Cofactor25577
