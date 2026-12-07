import LinearChartForms
import Form38641x15
import Form38641x79
namespace Cofactor38641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1274106104) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38641^2) : False := by
  apply PowerfulCofactorCharts.exclude 38641 1274106104 197 [(-38191,5880),(-26159,28440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38641Form15.verified
  · exact Cofactor38641Form79.verified
end Cofactor38641
