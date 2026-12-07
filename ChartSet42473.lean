import LinearChartForms
import Form42473x112
namespace Cofactor42473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1196269993) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42473^2) : False := by
  apply PowerfulCofactorCharts.exclude 42473 1196269993 207 [(-17385,38752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42473Form112.verified
end Cofactor42473
