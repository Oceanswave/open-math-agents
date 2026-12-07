import Form5321x35
import Form5321x40
namespace Cofactor5321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4777958007) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5321^2) : False := by
  apply PowerfulCofactorCharts.exclude 5321 4777958007 73 [(-2871,4480),(-2121,4880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor5321Form35.verified
  · exact Cofactor5321Form40.verified
end Cofactor5321
