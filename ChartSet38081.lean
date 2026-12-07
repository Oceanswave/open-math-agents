import LinearChartForms
import Form38081x40
import Form38081x65
namespace Cofactor38081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1286566596) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38081^2) : False := by
  apply PowerfulCofactorCharts.exclude 38081 1286566596 196 [(-34881,15280),(-29631,23920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38081Form40.verified
  · exact Cofactor38081Form65.verified
end Cofactor38081
