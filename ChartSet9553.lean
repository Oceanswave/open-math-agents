import Form9553x12
import Form9553x33
namespace Cofactor9553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3234530986) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9553^2) : False := by
  apply PowerfulCofactorCharts.exclude 9553 3234530986 98 [(-9265,2328),(-7375,6072)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor9553Form12.verified
  · exact Cofactor9553Form33.verified
end Cofactor9553
