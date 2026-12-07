import LinearChartForms
import Form27337x21
namespace Cofactor27337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1604737245) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27337^2) : False := by
  apply PowerfulCofactorCharts.exclude 27337 1604737245 166 [(-26455,6888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27337Form21.verified
end Cofactor27337
