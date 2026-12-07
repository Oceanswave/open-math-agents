import LinearChartForms
import Form30617x61
import Form30617x116
namespace Cofactor30617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1487976520) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30617^2) : False := by
  apply PowerfulCofactorCharts.exclude 30617 1487976520 175 [(-23175,20008),(-3705,30392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor30617Form61.verified
  · exact Cofactor30617Form116.verified
end Cofactor30617
