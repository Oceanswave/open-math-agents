import LinearChartForms
import Form25721x11
import Form25721x80
namespace Cofactor25721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1671267373) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25721^2) : False := by
  apply PowerfulCofactorCharts.exclude 25721 1671267373 161 [(-25479,3520),(-12921,22240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor25721Form11.verified
  · exact Cofactor25721Form80.verified
end Cofactor25721
