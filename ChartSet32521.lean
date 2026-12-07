import LinearChartForms
import Form32521x11
import Form32521x75
namespace Cofactor32521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1429317047) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32521^2) : False := by
  apply PowerfulCofactorCharts.exclude 32521 1429317047 181 [(-32279,3960),(-21271,24600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor32521Form11.verified
  · exact Cofactor32521Form75.verified
end Cofactor32521
