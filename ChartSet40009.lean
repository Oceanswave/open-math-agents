import LinearChartForms
import Form40009x3
namespace Cofactor40009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1244894944) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40009^2) : False := by
  apply PowerfulCofactorCharts.exclude 40009 1244894944 201 [(-39991,1200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40009Form3.verified
end Cofactor40009
