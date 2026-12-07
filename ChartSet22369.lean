import LinearChartForms
import Form22369x60
namespace Cofactor22369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1834313045) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22369^2) : False := by
  apply PowerfulCofactorCharts.exclude 22369 1834313045 150 [(-15169,16440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22369Form60.verified
end Cofactor22369
