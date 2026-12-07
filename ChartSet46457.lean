import LinearChartForms
import Form46457x44
namespace Cofactor46457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1126861116) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46457^2) : False := by
  apply PowerfulCofactorCharts.exclude 46457 1126861116 216 [(-42585,18568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46457Form44.verified
end Cofactor46457
