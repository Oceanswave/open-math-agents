import LinearChartForms
import Form29129x85
namespace Cofactor29129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1538228253) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29129^2) : False := by
  apply PowerfulCofactorCharts.exclude 29129 1538228253 171 [(-14679,25160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29129Form85.verified
end Cofactor29129
