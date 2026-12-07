import LinearChartForms
import Form46489x92
namespace Cofactor46489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1126343952) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46489^2) : False := by
  apply PowerfulCofactorCharts.exclude 46489 1126343952 216 [(-29561,35880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46489Form92.verified
end Cofactor46489
