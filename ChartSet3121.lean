import Form3121x39
namespace Cofactor3121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6818811035) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3121^2) : False := by
  apply PowerfulCofactorCharts.exclude 3121 6818811035 56 [(-79,3120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3121Form39.verified
end Cofactor3121
