import LinearChartForms
import Form14897x16
namespace Cofactor14897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2405314979) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14897^2) : False := by
  apply PowerfulCofactorCharts.exclude 14897 2405314979 123 [(-14385,3872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14897Form16.verified
end Cofactor14897
