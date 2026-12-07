import LinearChartForms
import Form18721x15
import Form18721x80
namespace Cofactor18721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2065468006) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18721^2) : False := by
  apply PowerfulCofactorCharts.exclude 18721 2065468006 137 [(-18271,4080),(-5921,17760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor18721Form15.verified
  · exact Cofactor18721Form80.verified
end Cofactor18721
