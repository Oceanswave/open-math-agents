import LinearChartForms
import Form27073x63
namespace Cofactor27073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1615152667) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27073^2) : False := by
  apply PowerfulCofactorCharts.exclude 27073 1615152667 165 [(-19135,19152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27073Form63.verified
end Cofactor27073
