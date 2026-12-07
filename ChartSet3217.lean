import Form3217x9
namespace Cofactor3217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6682471684) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3217^2) : False := by
  apply PowerfulCofactorCharts.exclude 3217 6682471684 57 [(-3055,1008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3217Form9.verified
end Cofactor3217
