import LinearChartForms
import Form25169x80
namespace Cofactor25169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1695614781) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25169^2) : False := by
  apply PowerfulCofactorCharts.exclude 25169 1695614781 159 [(-12369,21920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25169Form80.verified
end Cofactor25169
