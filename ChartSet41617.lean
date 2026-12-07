import LinearChartForms
import Form41617x1
namespace Cofactor41617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1212617935) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41617^2) : False := by
  apply PowerfulCofactorCharts.exclude 41617 1212617935 205 [(-41615,408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41617Form1.verified
end Cofactor41617
