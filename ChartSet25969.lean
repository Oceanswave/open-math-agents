import LinearChartForms
import Form25969x88
namespace Cofactor25969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1660610132) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25969^2) : False := by
  apply PowerfulCofactorCharts.exclude 25969 1660610132 162 [(-10481,23760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25969Form88.verified
end Cofactor25969
