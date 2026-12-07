import LinearChartForms
import Form38873x8
namespace Cofactor38873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1269031675) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38873^2) : False := by
  apply PowerfulCofactorCharts.exclude 38873 1269031675 198 [(-38745,3152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38873Form8.verified
end Cofactor38873
