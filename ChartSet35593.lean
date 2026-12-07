import LinearChartForms
import Form35593x117
namespace Cofactor35593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1345844150) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35593^2) : False := by
  apply PowerfulCofactorCharts.exclude 35593 1345844150 189 [(-8215,34632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35593Form117.verified
end Cofactor35593
