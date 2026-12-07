import LinearChartForms
import Form26641x100
namespace Cofactor26641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1632566269) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26641^2) : False := by
  apply PowerfulCofactorCharts.exclude 26641 1632566269 164 [(-6641,25800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26641Form100.verified
end Cofactor26641
