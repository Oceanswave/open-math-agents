import LinearChartForms
import Form35897x56
namespace Cofactor35897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1338235041) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35897^2) : False := by
  apply PowerfulCofactorCharts.exclude 35897 1338235041 190 [(-29625,20272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35897Form56.verified
end Cofactor35897
