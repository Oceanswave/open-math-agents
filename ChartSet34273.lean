import LinearChartForms
import Form34273x28
namespace Cofactor34273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1380182194) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34273^2) : False := by
  apply PowerfulCofactorCharts.exclude 34273 1380182194 186 [(-32705,10248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34273Form28.verified
end Cofactor34273
