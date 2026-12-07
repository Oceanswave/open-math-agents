import Form8857x24
import Form8857x64
namespace Cofactor8857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3401836249) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8857^2) : False := by
  apply PowerfulCofactorCharts.exclude 8857 3401836249 95 [(-7705,4368),(-665,8832)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor8857Form24.verified
  · exact Cofactor8857Form64.verified
end Cofactor8857
