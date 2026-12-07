import LinearChartForms
import Form40673x73
import Form40673x137
namespace Cofactor40673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1231308932) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40673^2) : False := by
  apply PowerfulCofactorCharts.exclude 40673 1231308932 202 [(-30015,27448),(-3135,40552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor40673Form73.verified
  · exact Cofactor40673Form137.verified
end Cofactor40673
