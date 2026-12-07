import LinearChartForms
import Form33961x115
namespace Cofactor33961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1388622468) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33961^2) : False := by
  apply PowerfulCofactorCharts.exclude 33961 1388622468 185 [(-7511,33120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33961Form115.verified
end Cofactor33961
