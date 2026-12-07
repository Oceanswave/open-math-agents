import LinearChartForms
import Form36209x103
namespace Cofactor36209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1330536564) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36209^2) : False := by
  apply PowerfulCofactorCharts.exclude 36209 1330536564 191 [(-14991,32960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36209Form103.verified
end Cofactor36209
