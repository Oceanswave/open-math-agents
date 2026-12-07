import Form8633x13
import Form8633x52
namespace Cofactor8633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3460429511) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8633^2) : False := by
  apply PowerfulCofactorCharts.exclude 8633 3460429511 93 [(-8295,2392),(-3225,8008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor8633Form13.verified
  · exact Cofactor8633Form52.verified
end Cofactor8633
