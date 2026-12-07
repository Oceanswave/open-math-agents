import LinearChartForms
import Form15881x16
namespace Cofactor15881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2304902738) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15881^2) : False := by
  apply PowerfulCofactorCharts.exclude 15881 2304902738 127 [(-15369,4000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15881Form16.verified
end Cofactor15881
