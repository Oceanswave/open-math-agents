import LinearChartForms
import Form20873x67
namespace Cofactor20873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1920943475) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20873^2) : False := by
  apply PowerfulCofactorCharts.exclude 20873 1920943475 145 [(-11895,17152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20873Form67.verified
end Cofactor20873
