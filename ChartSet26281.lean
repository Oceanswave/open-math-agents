import LinearChartForms
import Form26281x80
import Form26281x109
namespace Cofactor26281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1647441152) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26281^2) : False := by
  apply PowerfulCofactorCharts.exclude 26281 1647441152 163 [(-13481,22560),(-2519,26160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor26281Form80.verified
  · exact Cofactor26281Form109.verified
end Cofactor26281
