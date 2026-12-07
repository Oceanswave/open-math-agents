import LinearChartForms
import Form23657x91
import Form23657x101
namespace Cofactor23657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1767114624) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23657^2) : False := by
  apply PowerfulCofactorCharts.exclude 23657 1767114624 154 [(-7095,22568),(-3255,23432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor23657Form91.verified
  · exact Cofactor23657Form101.verified
end Cofactor23657
