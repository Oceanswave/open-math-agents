import LinearChartForms
import Form26713x12
namespace Cofactor26713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1629631428) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26713^2) : False := by
  apply PowerfulCofactorCharts.exclude 26713 1629631428 164 [(-26425,3912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26713Form12.verified
end Cofactor26713
