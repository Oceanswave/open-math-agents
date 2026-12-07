import Form3361x15
namespace Cofactor3361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6490211148) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3361^2) : False := by
  apply PowerfulCofactorCharts.exclude 3361 6490211148 58 [(-2911,1680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3361Form15.verified
end Cofactor3361
