import LinearChartForms
import Form42041x4
import Form42041x100
namespace Cofactor42041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1204451016) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42041^2) : False := by
  apply PowerfulCofactorCharts.exclude 42041 1204451016 206 [(-42009,1640),(-22041,35800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor42041Form4.verified
  · exact Cofactor42041Form100.verified
end Cofactor42041
