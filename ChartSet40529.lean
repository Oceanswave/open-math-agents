import LinearChartForms
import Form40529x23
namespace Cofactor40529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1234223777) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40529^2) : False := by
  apply PowerfulCofactorCharts.exclude 40529 1234223777 202 [(-39471,9200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40529Form23.verified
end Cofactor40529
