import LinearChartForms
import Form27257x19
import Form27257x109
namespace Cofactor27257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1607875675) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27257^2) : False := by
  apply PowerfulCofactorCharts.exclude 27257 1607875675 166 [(-26535,6232),(-3495,27032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor27257Form19.verified
  · exact Cofactor27257Form109.verified
end Cofactor27257
