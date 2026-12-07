import LinearChartForms
import Form32777x4
import Form32777x116
namespace Cofactor32777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1421865010) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32777^2) : False := by
  apply PowerfulCofactorCharts.exclude 32777 1421865010 182 [(-32745,1448),(-5865,32248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor32777Form4.verified
  · exact Cofactor32777Form116.verified
end Cofactor32777
