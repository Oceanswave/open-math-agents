import LinearChartForms
import Form42337x44
namespace Cofactor42337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1198830492) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42337^2) : False := by
  apply PowerfulCofactorCharts.exclude 42337 1198830492 206 [(-38465,17688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42337Form44.verified
end Cofactor42337
