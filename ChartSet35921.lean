import LinearChartForms
import Form35921x95
import Form35921x100
namespace Cofactor35921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1337638896) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35921^2) : False := by
  apply PowerfulCofactorCharts.exclude 35921 1337638896 190 [(-17871,31160),(-15921,32200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35921Form95.verified
  · exact Cofactor35921Form100.verified
end Cofactor35921
