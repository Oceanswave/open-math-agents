import LinearChartForms
import Form21361x25
import Form21361x56
namespace Cofactor21361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1891574487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21361^2) : False := by
  apply PowerfulCofactorCharts.exclude 21361 1891574487 147 [(-20111,7200),(-15089,15120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor21361Form25.verified
  · exact Cofactor21361Form56.verified
end Cofactor21361
