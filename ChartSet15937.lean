import LinearChartForms
import Form15937x36
namespace Cofactor15937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2299500205) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15937^2) : False := by
  apply PowerfulCofactorCharts.exclude 15937 2299500205 127 [(-13345,8712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15937Form36.verified
end Cofactor15937
