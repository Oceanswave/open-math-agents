import Form10009x3
namespace Cofactor10009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3135528180) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10009^2) : False := by
  apply PowerfulCofactorCharts.exclude 10009 3135528180 101 [(-9991,600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10009Form3.verified
end Cofactor10009
