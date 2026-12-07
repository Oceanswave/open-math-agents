import LinearChartForms
import Form38417x1
import Form38417x44
namespace Cofactor38417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1279053968) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38417^2) : False := by
  apply PowerfulCofactorCharts.exclude 38417 1279053968 197 [(-38415,392),(-34545,16808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38417Form1.verified
  · exact Cofactor38417Form44.verified
end Cofactor38417
