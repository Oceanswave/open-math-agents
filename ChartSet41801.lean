import LinearChartForms
import Form41801x140
namespace Cofactor41801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1209056845) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41801^2) : False := by
  apply PowerfulCofactorCharts.exclude 41801 1209056845 205 [(-2601,41720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41801Form140.verified
end Cofactor41801
