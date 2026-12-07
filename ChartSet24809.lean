import LinearChartForms
import Form24809x28
namespace Cofactor24809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1711978587) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24809^2) : False := by
  apply PowerfulCofactorCharts.exclude 24809 1711978587 158 [(-23241,8680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24809Form28.verified
end Cofactor24809
