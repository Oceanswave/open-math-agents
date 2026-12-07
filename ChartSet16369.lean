import LinearChartForms
import Form16369x60
namespace Cofactor16369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2258862186) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16369^2) : False := by
  apply PowerfulCofactorCharts.exclude 16369 2258862186 128 [(-9169,13560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16369Form60.verified
end Cofactor16369
