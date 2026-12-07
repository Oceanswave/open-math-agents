import LinearChartForms
import Form33521x89
namespace Cofactor33521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1400747503) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33521^2) : False := by
  apply PowerfulCofactorCharts.exclude 33521 1400747503 184 [(-17679,28480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33521Form89.verified
end Cofactor33521
