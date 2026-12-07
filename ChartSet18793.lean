import LinearChartForms
import Form18793x37
namespace Cofactor18793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2060189132) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18793^2) : False := by
  apply PowerfulCofactorCharts.exclude 18793 2060189132 138 [(-16055,9768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18793Form37.verified
end Cofactor18793
