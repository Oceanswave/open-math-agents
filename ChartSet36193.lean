import LinearChartForms
import Form36193x52
import Form36193x132
namespace Cofactor36193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1330928666) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36193^2) : False := by
  apply PowerfulCofactorCharts.exclude 36193 1330928666 191 [(-30785,19032),(-1345,36168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor36193Form52.verified
  · exact Cofactor36193Form132.verified
end Cofactor36193
