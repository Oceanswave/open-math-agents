import LinearChartForms
import Form29857x36
import Form29857x84
namespace Cofactor29857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1513121221) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29857^2) : False := by
  apply PowerfulCofactorCharts.exclude 29857 1513121221 173 [(-27265,12168),(-15745,25368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor29857Form36.verified
  · exact Cofactor29857Form84.verified
end Cofactor29857
