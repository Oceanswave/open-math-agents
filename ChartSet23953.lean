import LinearChartForms
import Form23953x72
import Form23953x87
namespace Cofactor23953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1752526356) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23953^2) : False := by
  apply PowerfulCofactorCharts.exclude 23953 1752526356 155 [(-13585,19728),(-8815,22272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor23953Form72.verified
  · exact Cofactor23953Form87.verified
end Cofactor23953
