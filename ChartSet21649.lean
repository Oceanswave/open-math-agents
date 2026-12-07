import LinearChartForms
import Form21649x65
namespace Cofactor21649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1874761131) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21649^2) : False := by
  apply PowerfulCofactorCharts.exclude 21649 1874761131 148 [(-13199,17160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21649Form65.verified
end Cofactor21649
