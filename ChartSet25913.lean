import LinearChartForms
import Form25913x53
namespace Cofactor25913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1663001743) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25913^2) : False := by
  apply PowerfulCofactorCharts.exclude 25913 1663001743 161 [(-20295,16112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25913Form53.verified
end Cofactor25913
