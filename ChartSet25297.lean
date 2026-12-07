import LinearChartForms
import Form25297x4
import Form25297x31
namespace Cofactor25297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1689890199) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25297^2) : False := by
  apply PowerfulCofactorCharts.exclude 25297 1689890199 160 [(-25265,1272),(-23375,9672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor25297Form4.verified
  · exact Cofactor25297Form31.verified
end Cofactor25297
