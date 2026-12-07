import Form16441x75
import Form16441x85
namespace Cofactor16441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2252262546) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16441^2) : False := by
  apply PowerfulCofactorCharts.exclude 16441 2252262546 129 [(-5191,15600),(-1991,16320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor16441Form75.verified
  · exact Cofactor16441Form85.verified
end Cofactor16441
