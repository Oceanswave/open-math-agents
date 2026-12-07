import LinearChartForms
import Form34961x80
namespace Cofactor34961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1362015145) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34961^2) : False := by
  apply PowerfulCofactorCharts.exclude 34961 1362015145 187 [(-22161,27040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34961Form80.verified
end Cofactor34961
