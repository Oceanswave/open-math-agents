import LinearChartForms
import Form26297x64
namespace Cofactor26297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1646772844) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26297^2) : False := by
  apply PowerfulCofactorCharts.exclude 26297 1646772844 163 [(-18105,19072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26297Form64.verified
end Cofactor26297
