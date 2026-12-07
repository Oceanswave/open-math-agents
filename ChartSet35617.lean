import LinearChartForms
import Form35617x84
namespace Cofactor35617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1345239497) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35617^2) : False := by
  apply PowerfulCofactorCharts.exclude 35617 1345239497 189 [(-21505,28392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35617Form84.verified
end Cofactor35617
