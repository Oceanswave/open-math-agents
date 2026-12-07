import LinearChartForms
import Form39673x53
import Form39673x107
namespace Cofactor39673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1251913933) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39673^2) : False := by
  apply PowerfulCofactorCharts.exclude 39673 1251913933 200 [(-34055,20352),(-16775,35952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor39673Form53.verified
  · exact Cofactor39673Form107.verified
end Cofactor39673
