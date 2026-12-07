import LinearChartForms
import Form33601x124
namespace Cofactor33601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1398523277) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33601^2) : False := by
  apply PowerfulCofactorCharts.exclude 33601 1398523277 184 [(-2849,33480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33601Form124.verified
end Cofactor33601
