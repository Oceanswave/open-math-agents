import LinearChartForms
import Form32057x4
namespace Cofactor32057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1443076151) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32057^2) : False := by
  apply PowerfulCofactorCharts.exclude 32057 1443076151 180 [(-32025,1432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32057Form4.verified
end Cofactor32057
