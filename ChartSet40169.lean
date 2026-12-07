import LinearChartForms
import Form40169x13
namespace Cofactor40169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1241586993) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40169^2) : False := by
  apply PowerfulCofactorCharts.exclude 40169 1241586993 201 [(-39831,5200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40169Form13.verified
end Cofactor40169
