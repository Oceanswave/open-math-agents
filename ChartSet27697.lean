import LinearChartForms
import Form27697x111
namespace Cofactor27697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1590801580) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27697^2) : False := by
  apply PowerfulCofactorCharts.exclude 27697 1590801580 167 [(-3055,27528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27697Form111.verified
end Cofactor27697
