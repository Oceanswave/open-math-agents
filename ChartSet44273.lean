import LinearChartForms
import Form44273x128
namespace Cofactor44273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1163621847) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44273^2) : False := by
  apply PowerfulCofactorCharts.exclude 44273 1163621847 211 [(-11505,42752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44273Form128.verified
end Cofactor44273
