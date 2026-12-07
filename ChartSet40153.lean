import LinearChartForms
import Form40153x72
namespace Cofactor40153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1241916799) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40153^2) : False := by
  apply PowerfulCofactorCharts.exclude 40153 1241916799 201 [(-29785,26928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40153Form72.verified
end Cofactor40153
