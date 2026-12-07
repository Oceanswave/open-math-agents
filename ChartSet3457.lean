import Form3457x39
namespace Cofactor3457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6369493734) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3457^2) : False := by
  apply PowerfulCofactorCharts.exclude 3457 6369493734 59 [(-415,3432)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3457Form39.verified
end Cofactor3457
