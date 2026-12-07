import LinearChartForms
import Form33577x51
namespace Cofactor33577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1399189617) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33577^2) : False := by
  apply PowerfulCofactorCharts.exclude 33577 1399189617 184 [(-28375,17952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33577Form51.verified
end Cofactor33577
