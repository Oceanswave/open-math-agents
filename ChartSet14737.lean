import LinearChartForms
import Form14737x24
namespace Cofactor14737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2422693339) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14737^2) : False := by
  apply PowerfulCofactorCharts.exclude 14737 2422693339 122 [(-13585,5712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14737Form24.verified
end Cofactor14737
