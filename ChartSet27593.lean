import LinearChartForms
import Form27593x32
import Form27593x67
namespace Cofactor27593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1594796303) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27593^2) : False := by
  apply PowerfulCofactorCharts.exclude 27593 1594796303 167 [(-25545,10432),(-18615,20368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor27593Form32.verified
  · exact Cofactor27593Form67.verified
end Cofactor27593
