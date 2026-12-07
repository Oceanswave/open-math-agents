import LinearChartForms
import Form25633x72
namespace Cofactor25633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1675090244) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25633^2) : False := by
  apply PowerfulCofactorCharts.exclude 25633 1675090244 161 [(-15265,20592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25633Form72.verified
end Cofactor25633
