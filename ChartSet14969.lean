import LinearChartForms
import Form14969x85
namespace Cofactor14969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2397595835) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14969^2) : False := by
  apply PowerfulCofactorCharts.exclude 14969 2397595835 123 [(-519,14960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14969Form85.verified
end Cofactor14969
