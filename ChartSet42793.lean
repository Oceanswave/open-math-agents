import LinearChartForms
import Form42793x77
namespace Cofactor42793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1190298844) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42793^2) : False := by
  apply PowerfulCofactorCharts.exclude 42793 1190298844 207 [(-30935,29568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42793Form77.verified
end Cofactor42793
