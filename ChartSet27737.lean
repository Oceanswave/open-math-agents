import LinearChartForms
import Form27737x29
namespace Cofactor27737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1589271797) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27737^2) : False := by
  apply PowerfulCofactorCharts.exclude 27737 1589271797 167 [(-26055,9512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27737Form29.verified
end Cofactor27737
