import LinearChartForms
import Form46273x97
namespace Cofactor46273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1129846374) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46273^2) : False := by
  apply PowerfulCofactorCharts.exclude 46273 1129846374 216 [(-27455,37248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46273Form97.verified
end Cofactor46273
