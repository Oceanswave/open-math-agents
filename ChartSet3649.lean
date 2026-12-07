import Form3649x7
import Form3649x20
namespace Cofactor3649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6144057321) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3649^2) : False := by
  apply PowerfulCofactorCharts.exclude 3649 6144057321 61 [(-3551,840),(-2849,2280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor3649Form7.verified
  · exact Cofactor3649Form20.verified
end Cofactor3649
