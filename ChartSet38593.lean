import LinearChartForms
import Form38593x57
namespace Cofactor38593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1275162330) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38593^2) : False := by
  apply PowerfulCofactorCharts.exclude 38593 1275162330 197 [(-32095,21432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38593Form57.verified
end Cofactor38593
