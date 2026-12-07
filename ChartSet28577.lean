import LinearChartForms
import Form28577x4
import Form28577x76
namespace Cofactor28577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1557973541) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28577^2) : False := by
  apply PowerfulCofactorCharts.exclude 28577 1557973541 170 [(-28545,1352),(-17025,22952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor28577Form4.verified
  · exact Cofactor28577Form76.verified
end Cofactor28577
