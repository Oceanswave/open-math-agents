import LinearChartForms
import Form14593x72
namespace Cofactor14593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2438604922) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14593^2) : False := by
  apply PowerfulCofactorCharts.exclude 14593 2438604922 121 [(-4225,13968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14593Form72.verified
end Cofactor14593
