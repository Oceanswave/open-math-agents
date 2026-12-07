import Form17921x89
namespace Cofactor17921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2126488350) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17921^2) : False := by
  apply PowerfulCofactorCharts.exclude 17921 2126488350 134 [(-2079,17800)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17921Form89.verified
end Cofactor17921
