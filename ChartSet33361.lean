import LinearChartForms
import Form33361x31
import Form33361x95
namespace Cofactor33361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1405222605) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33361^2) : False := by
  apply PowerfulCofactorCharts.exclude 33361 1405222605 183 [(-31439,11160),(-15311,29640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor33361Form31.verified
  · exact Cofactor33361Form95.verified
end Cofactor33361
