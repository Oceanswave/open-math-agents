import LinearChartForms
import Form14713x32
namespace Cofactor14713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2425327239) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14713^2) : False := by
  apply PowerfulCofactorCharts.exclude 14713 2425327239 122 [(-12665,7488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14713Form32.verified
end Cofactor14713
