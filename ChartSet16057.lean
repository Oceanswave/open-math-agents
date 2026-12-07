import LinearChartForms
import Form16057x51
namespace Cofactor16057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2288029201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16057^2) : False := by
  apply PowerfulCofactorCharts.exclude 16057 2288029201 127 [(-10855,11832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16057Form51.verified
end Cofactor16057
