import LinearChartForms
import Form25313x47
import Form25313x112
namespace Cofactor25313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1689178020) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25313^2) : False := by
  apply PowerfulCofactorCharts.exclude 25313 1689178020 160 [(-20895,14288),(-225,25312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor25313Form47.verified
  · exact Cofactor25313Form112.verified
end Cofactor25313
