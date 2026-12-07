import LinearChartForms
import Form18713x32
namespace Cofactor18713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2066056637) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18713^2) : False := by
  apply PowerfulCofactorCharts.exclude 18713 2066056637 137 [(-16665,8512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18713Form32.verified
end Cofactor18713
