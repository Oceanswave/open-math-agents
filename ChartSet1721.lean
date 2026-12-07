import Form1721x11
namespace Cofactor1721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10140294951) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1721^2) : False := by
  apply PowerfulCofactorCharts.exclude 1721 10140294951 42 [(-1479,880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1721Form11.verified
end Cofactor1721
