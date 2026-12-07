import LinearChartForms
import Form19289x40
namespace Cofactor19289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2024718692) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19289^2) : False := by
  apply PowerfulCofactorCharts.exclude 19289 2024718692 139 [(-16089,10640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19289Form40.verified
end Cofactor19289
