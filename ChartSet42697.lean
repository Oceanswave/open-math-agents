import LinearChartForms
import Form42697x116
namespace Cofactor42697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1192082356) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42697^2) : False := by
  apply PowerfulCofactorCharts.exclude 42697 1192082356 207 [(-15785,39672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42697Form116.verified
end Cofactor42697
