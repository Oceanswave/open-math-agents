import LinearChartForms
import Form16073x68
namespace Cofactor16073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2286510524) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16073^2) : False := by
  apply PowerfulCofactorCharts.exclude 16073 2286510524 127 [(-6825,14552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16073Form68.verified
end Cofactor16073
