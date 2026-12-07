import LinearChartForms
import Form43633x28
namespace Cofactor43633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1174972724) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43633^2) : False := by
  apply PowerfulCofactorCharts.exclude 43633 1174972724 209 [(-42065,11592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43633Form28.verified
end Cofactor43633
