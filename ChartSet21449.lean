import LinearChartForms
import Form21449x43
import Form21449x100
namespace Cofactor21449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1886397164) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21449^2) : False := by
  apply PowerfulCofactorCharts.exclude 21449 1886397164 147 [(-17751,12040),(-1449,21400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor21449Form43.verified
  · exact Cofactor21449Form100.verified
end Cofactor21449
