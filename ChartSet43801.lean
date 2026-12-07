import LinearChartForms
import Form43801x76
namespace Cofactor43801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1171966372) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43801^2) : False := by
  apply PowerfulCofactorCharts.exclude 43801 1171966372 210 [(-32249,29640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43801Form76.verified
end Cofactor43801
