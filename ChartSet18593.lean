import LinearChartForms
import Form18593x47
namespace Cofactor18593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2074936712) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18593^2) : False := by
  apply PowerfulCofactorCharts.exclude 18593 2074936712 137 [(-14175,12032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18593Form47.verified
end Cofactor18593
