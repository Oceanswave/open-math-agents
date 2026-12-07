import Form6001x15
import Form6001x49
namespace Cofactor6001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4409832392) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6001^2) : False := by
  apply PowerfulCofactorCharts.exclude 6001 4409832392 78 [(-5551,2280),(-1199,5880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor6001Form15.verified
  · exact Cofactor6001Form49.verified
end Cofactor6001
