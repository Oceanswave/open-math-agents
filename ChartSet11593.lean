import Form11593x12
namespace Cofactor11593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2842980912) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11593^2) : False := by
  apply PowerfulCofactorCharts.exclude 11593 2842980912 108 [(-11305,2568)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11593Form12.verified
end Cofactor11593
