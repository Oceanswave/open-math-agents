import Form5689x8
namespace Cofactor5689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4569624826) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5689^2) : False := by
  apply PowerfulCofactorCharts.exclude 5689 4569624826 76 [(-5561,1200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5689Form8.verified
end Cofactor5689
