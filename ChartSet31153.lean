import LinearChartForms
import Form31153x88
namespace Cofactor31153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1470859707) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31153^2) : False := by
  apply PowerfulCofactorCharts.exclude 31153 1470859707 177 [(-15665,26928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31153Form88.verified
end Cofactor31153
