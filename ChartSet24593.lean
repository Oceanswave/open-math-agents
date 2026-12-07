import LinearChartForms
import Form24593x92
namespace Cofactor24593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1721988160) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24593^2) : False := by
  apply PowerfulCofactorCharts.exclude 24593 1721988160 157 [(-7665,23368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24593Form92.verified
end Cofactor24593
