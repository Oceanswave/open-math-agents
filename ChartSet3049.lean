import Form3049x32
namespace Cofactor3049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6925740551) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3049^2) : False := by
  apply PowerfulCofactorCharts.exclude 3049 6925740551 56 [(-1001,2880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3049Form32.verified
end Cofactor3049
