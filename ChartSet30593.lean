import LinearChartForms
import Form30593x52
namespace Cofactor30593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1488754623) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30593^2) : False := by
  apply PowerfulCofactorCharts.exclude 30593 1488754623 175 [(-25185,17368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30593Form52.verified
end Cofactor30593
