import Form8353x28
namespace Cofactor8353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3537334910) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8353^2) : False := by
  apply PowerfulCofactorCharts.exclude 8353 3537334910 92 [(-6785,4872)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8353Form28.verified
end Cofactor8353
