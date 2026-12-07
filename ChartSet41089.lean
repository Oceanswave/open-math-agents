import LinearChartForms
import Form41089x33
import Form41089x65
namespace Cofactor41089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1222984031) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41089^2) : False := by
  apply PowerfulCofactorCharts.exclude 41089 1222984031 203 [(-38911,13200),(-32639,24960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor41089Form33.verified
  · exact Cofactor41089Form65.verified
end Cofactor41089
