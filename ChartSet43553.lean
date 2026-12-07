import LinearChartForms
import Form43553x17
import Form43553x143
namespace Cofactor43553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1176411110) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43553^2) : False := by
  apply PowerfulCofactorCharts.exclude 43553 1176411110 209 [(-42975,7072),(-2655,43472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor43553Form17.verified
  · exact Cofactor43553Form143.verified
end Cofactor43553
