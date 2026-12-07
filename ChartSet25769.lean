import LinearChartForms
import Form25769x13
import Form25769x112
namespace Cofactor25769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1669191344) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25769^2) : False := by
  apply PowerfulCofactorCharts.exclude 25769 1669191344 161 [(-25431,4160),(-681,25760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor25769Form13.verified
  · exact Cofactor25769Form112.verified
end Cofactor25769
