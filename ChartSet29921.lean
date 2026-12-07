import LinearChartForms
import Form29921x55
namespace Cofactor29921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1510962775) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29921^2) : False := by
  apply PowerfulCofactorCharts.exclude 29921 1510962775 173 [(-23871,18040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29921Form55.verified
end Cofactor29921
