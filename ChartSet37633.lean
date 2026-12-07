import LinearChartForms
import Form37633x97
namespace Cofactor37633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1296757019) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37633^2) : False := by
  apply PowerfulCofactorCharts.exclude 37633 1296757019 194 [(-18815,32592)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37633Form97.verified
end Cofactor37633
