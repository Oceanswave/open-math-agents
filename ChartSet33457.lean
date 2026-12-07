import LinearChartForms
import Form33457x81
namespace Cofactor33457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1402533263) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33457^2) : False := by
  apply PowerfulCofactorCharts.exclude 33457 1402533263 183 [(-20335,26568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33457Form81.verified
end Cofactor33457
