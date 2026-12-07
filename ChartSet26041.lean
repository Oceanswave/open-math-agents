import LinearChartForms
import Form26041x21
namespace Cofactor26041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1657547805) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26041^2) : False := by
  apply PowerfulCofactorCharts.exclude 26041 1657547805 162 [(-25159,6720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26041Form21.verified
end Cofactor26041
