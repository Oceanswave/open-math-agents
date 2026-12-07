import LinearChartForms
import Form25153x57
namespace Cofactor25153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1696333767) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25153^2) : False := by
  apply PowerfulCofactorCharts.exclude 25153 1696333767 159 [(-18655,16872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25153Form57.verified
end Cofactor25153
