import LinearChartForms
import Form19601x1
import Form19601x65
namespace Cofactor19601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2003175571) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19601^2) : False := by
  apply PowerfulCofactorCharts.exclude 19601 2003175571 141 [(-19599,280),(-11151,16120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor19601Form1.verified
  · exact Cofactor19601Form65.verified
end Cofactor19601
