import LinearChartForms
import Form40193x103
namespace Cofactor40193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1241092694) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40193^2) : False := by
  apply PowerfulCofactorCharts.exclude 40193 1241092694 201 [(-18975,35432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40193Form103.verified
end Cofactor40193
