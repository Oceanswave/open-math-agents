import LinearChartForms
import Form23329x15
import Form23329x48
namespace Cofactor23329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1783639517) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23329^2) : False := by
  apply PowerfulCofactorCharts.exclude 23329 1783639517 153 [(-22879,4560),(-18721,13920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor23329Form15.verified
  · exact Cofactor23329Form48.verified
end Cofactor23329
