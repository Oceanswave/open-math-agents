import Form12833x8
import Form12833x17
namespace Cofactor12833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2656760291) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12833^2) : False := by
  apply PowerfulCofactorCharts.exclude 12833 2656760291 114 [(-12705,1808),(-12255,3808)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor12833Form8.verified
  · exact Cofactor12833Form17.verified
end Cofactor12833
