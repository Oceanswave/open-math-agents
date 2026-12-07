import LinearChartForms
import Form42689x92
namespace Cofactor42689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1192231283) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42689^2) : False := by
  apply PowerfulCofactorCharts.exclude 42689 1192231283 207 [(-25761,34040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42689Form92.verified
end Cofactor42689
