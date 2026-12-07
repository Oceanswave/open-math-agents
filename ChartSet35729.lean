import LinearChartForms
import Form35729x127
namespace Cofactor35729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1342426737) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35729^2) : False := by
  apply PowerfulCofactorCharts.exclude 35729 1342426737 190 [(-3471,35560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35729Form127.verified
end Cofactor35729
