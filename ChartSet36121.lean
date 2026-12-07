import LinearChartForms
import Form36121x20
import Form36121x61
namespace Cofactor36121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1332696706) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36121^2) : False := by
  apply PowerfulCofactorCharts.exclude 36121 1332696706 191 [(-35321,7560),(-28679,21960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor36121Form20.verified
  · exact Cofactor36121Form61.verified
end Cofactor36121
