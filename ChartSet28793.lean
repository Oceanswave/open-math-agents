import LinearChartForms
import Form28793x83
namespace Cofactor28793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1550172005) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28793^2) : False := by
  apply PowerfulCofactorCharts.exclude 28793 1550172005 170 [(-15015,24568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28793Form83.verified
end Cofactor28793
