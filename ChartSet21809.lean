import LinearChartForms
import Form21809x28
import Form21809x47
namespace Cofactor21809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1865580524) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21809^2) : False := by
  apply PowerfulCofactorCharts.exclude 21809 1865580524 148 [(-20241,8120),(-17391,13160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor21809Form28.verified
  · exact Cofactor21809Form47.verified
end Cofactor21809
