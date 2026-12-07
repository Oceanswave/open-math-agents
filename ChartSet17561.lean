import Form17561x20
import Form17561x44
namespace Cofactor17561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2155451916) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17561^2) : False := by
  apply PowerfulCofactorCharts.exclude 17561 2155451916 133 [(-16761,5240),(-13689,11000)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17561Form20.verified
  · exact Cofactor17561Form44.verified
end Cofactor17561
