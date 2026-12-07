import LinearChartForms
import Form26849x80
namespace Cofactor26849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1624123652) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26849^2) : False := by
  apply PowerfulCofactorCharts.exclude 26849 1624123652 164 [(-14049,22880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26849Form80.verified
end Cofactor26849
