import LinearChartForms
import Form30209x25
import Form30209x103
namespace Cofactor30209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1501344192) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30209^2) : False := by
  apply PowerfulCofactorCharts.exclude 30209 1501344192 174 [(-28959,8600),(-8991,28840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor30209Form25.verified
  · exact Cofactor30209Form103.verified
end Cofactor30209
