import Form4633x3
import Form4633x12
namespace Cofactor4633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5239980059) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4633^2) : False := by
  apply PowerfulCofactorCharts.exclude 4633 5239980059 69 [(-4615,408),(-4345,1608)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor4633Form3.verified
  · exact Cofactor4633Form12.verified
end Cofactor4633
