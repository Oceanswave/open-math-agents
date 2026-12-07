import LinearChartForms
import Form38449x132
namespace Cofactor38449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1278344189) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38449^2) : False := by
  apply PowerfulCofactorCharts.exclude 38449 1278344189 197 [(-3601,38280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38449Form132.verified
end Cofactor38449
