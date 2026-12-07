import Form3977x16
import Form3977x29
namespace Cofactor3977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5801417318) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3977^2) : False := by
  apply PowerfulCofactorCharts.exclude 3977 5801417318 64 [(-3465,1952),(-2295,3248)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor3977Form16.verified
  · exact Cofactor3977Form29.verified
end Cofactor3977
