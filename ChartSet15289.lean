import LinearChartForms
import Form15289x40
namespace Cofactor15289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2364023452) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15289^2) : False := by
  apply PowerfulCofactorCharts.exclude 15289 2364023452 124 [(-12089,9360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15289Form40.verified
end Cofactor15289
