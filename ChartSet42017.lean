import LinearChartForms
import Form42017x116
namespace Cofactor42017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1204909626) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42017^2) : False := by
  apply PowerfulCofactorCharts.exclude 42017 1204909626 205 [(-15105,39208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42017Form116.verified
end Cofactor42017
