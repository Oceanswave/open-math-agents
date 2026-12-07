import LinearChartForms
import Form33713x103
namespace Cofactor33713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1395424147) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33713^2) : False := by
  apply PowerfulCofactorCharts.exclude 33713 1395424147 184 [(-12495,31312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33713Form103.verified
end Cofactor33713
