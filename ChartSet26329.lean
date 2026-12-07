import LinearChartForms
import Form26329x27
import Form26329x48
namespace Cofactor26329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1645438260) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26329^2) : False := by
  apply PowerfulCofactorCharts.exclude 26329 1645438260 163 [(-24871,8640),(-21721,14880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor26329Form27.verified
  · exact Cofactor26329Form48.verified
end Cofactor26329
