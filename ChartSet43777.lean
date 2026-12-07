import LinearChartForms
import Form43777x136
namespace Cofactor43777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1172394673) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43777^2) : False := by
  apply PowerfulCofactorCharts.exclude 43777 1172394673 210 [(-6785,43248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43777Form136.verified
end Cofactor43777
