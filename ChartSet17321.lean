import Form17321x64
namespace Cofactor17321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2175316863) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17321^2) : False := by
  apply PowerfulCofactorCharts.exclude 17321 2175316863 132 [(-9129,14720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17321Form64.verified
end Cofactor17321
