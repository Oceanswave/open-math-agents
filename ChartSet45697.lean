import LinearChartForms
import Form45697x96
namespace Cofactor45697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1139320839) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45697^2) : False := by
  apply PowerfulCofactorCharts.exclude 45697 1139320839 214 [(-27265,36672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45697Form96.verified
end Cofactor45697
