import LinearChartForms
import Form23929x45
namespace Cofactor23929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1753697978) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23929^2) : False := by
  apply PowerfulCofactorCharts.exclude 23929 1753697978 155 [(-19879,13320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23929Form45.verified
end Cofactor23929
