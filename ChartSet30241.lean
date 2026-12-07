import LinearChartForms
import Form30241x96
namespace Cofactor30241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1500284891) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30241^2) : False := by
  apply PowerfulCofactorCharts.exclude 30241 1500284891 174 [(-11809,27840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30241Form96.verified
end Cofactor30241
