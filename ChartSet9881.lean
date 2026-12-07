import Form9881x40
import Form9881x59
namespace Cofactor9881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3162548794) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9881^2) : False := by
  apply PowerfulCofactorCharts.exclude 9881 3162548794 100 [(-6681,7280),(-2919,9440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor9881Form40.verified
  · exact Cofactor9881Form59.verified
end Cofactor9881
