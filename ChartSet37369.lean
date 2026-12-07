import LinearChartForms
import Form37369x45
namespace Cofactor37369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1302857298) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37369^2) : False := by
  apply PowerfulCofactorCharts.exclude 37369 1302857298 194 [(-33319,16920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37369Form45.verified
end Cofactor37369
