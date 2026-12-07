import LinearChartForms
import Form38897x71
import Form38897x89
namespace Cofactor38897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1268509614) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38897^2) : False := by
  apply PowerfulCofactorCharts.exclude 38897 1268509614 198 [(-28815,26128),(-23055,31328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor38897Form71.verified
  · exact Cofactor38897Form89.verified
end Cofactor38897
