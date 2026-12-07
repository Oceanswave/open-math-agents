import LinearChartForms
import Form45169x15
import Form45169x113
namespace Cofactor45169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1148182307) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45169^2) : False := by
  apply PowerfulCofactorCharts.exclude 45169 1148182307 213 [(-44719,6360),(-19631,40680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor45169Form15.verified
  · exact Cofactor45169Form113.verified
end Cofactor45169
