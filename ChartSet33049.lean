import LinearChartForms
import Form33049x125
namespace Cofactor33049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1414052777) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33049^2) : False := by
  apply PowerfulCofactorCharts.exclude 33049 1414052777 182 [(-1799,33000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33049Form125.verified
end Cofactor33049
