import Form2153x28
namespace Cofactor2153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8733905351) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2153^2) : False := by
  apply PowerfulCofactorCharts.exclude 2153 8733905351 47 [(-585,2072)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2153Form28.verified
end Cofactor2153
