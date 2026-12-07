import LinearChartForms
import Form19457x31
namespace Cofactor19457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2013047001) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19457^2) : False := by
  apply PowerfulCofactorCharts.exclude 19457 2013047001 140 [(-17535,8432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19457Form31.verified
end Cofactor19457
