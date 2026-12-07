import Form12553x3
namespace Cofactor12553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2696121637) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12553^2) : False := by
  apply PowerfulCofactorCharts.exclude 12553 2696121637 113 [(-12535,672)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12553Form3.verified
end Cofactor12553
