import LinearChartForms
import Form30713x28
namespace Cofactor30713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1484874245) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30713^2) : False := by
  apply PowerfulCofactorCharts.exclude 30713 1484874245 176 [(-29145,9688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30713Form28.verified
end Cofactor30713
