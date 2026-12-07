import LinearChartForms
import Form43049x32
namespace Cofactor43049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1185575245) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43049^2) : False := by
  apply PowerfulCofactorCharts.exclude 43049 1185575245 208 [(-41001,13120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43049Form32.verified
end Cofactor43049
