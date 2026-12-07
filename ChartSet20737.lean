import LinearChartForms
import Form20737x1
import Form20737x64
namespace Cofactor20737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1929333103) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20737^2) : False := by
  apply PowerfulCofactorCharts.exclude 20737 1929333103 145 [(-20735,288),(-12545,16512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor20737Form1.verified
  · exact Cofactor20737Form64.verified
end Cofactor20737
