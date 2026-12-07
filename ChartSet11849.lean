import Form11849x20
import Form11849x43
namespace Cofactor11849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2801883248) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11849^2) : False := by
  apply PowerfulCofactorCharts.exclude 11849 2801883248 109 [(-11049,4280),(-8151,8600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor11849Form20.verified
  · exact Cofactor11849Form43.verified
end Cofactor11849
