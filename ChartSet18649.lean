import LinearChartForms
import Form18649x35
import Form18649x93
namespace Cofactor18649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2070780826) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18649^2) : False := by
  apply PowerfulCofactorCharts.exclude 18649 2070780826 137 [(-16199,9240),(-1351,18600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor18649Form35.verified
  · exact Cofactor18649Form93.verified
end Cofactor18649
