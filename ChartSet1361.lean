import Form1361x20
namespace Cofactor1361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 11857662480) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1361^2) : False := by
  apply PowerfulCofactorCharts.exclude 1361 11857662480 37 [(-561,1240)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1361Form20.verified
end Cofactor1361
