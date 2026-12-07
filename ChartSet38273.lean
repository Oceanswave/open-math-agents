import LinearChartForms
import Form38273x32
namespace Cofactor38273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1282260205) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38273^2) : False := by
  apply PowerfulCofactorCharts.exclude 38273 1282260205 196 [(-36225,12352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38273Form32.verified
end Cofactor38273
