import LinearChartForms
import Form42169x12
namespace Cofactor42169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1202012450) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42169^2) : False := by
  apply PowerfulCofactorCharts.exclude 42169 1202012450 206 [(-41881,4920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42169Form12.verified
end Cofactor42169
