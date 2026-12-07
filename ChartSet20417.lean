import LinearChartForms
import Form20417x71
import Form20417x76
namespace Cofactor20417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1949440040) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20417^2) : False := by
  apply PowerfulCofactorCharts.exclude 20417 1949440040 143 [(-10335,17608),(-8865,18392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor20417Form71.verified
  · exact Cofactor20417Form76.verified
end Cofactor20417
