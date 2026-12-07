import Form3617x41
namespace Cofactor3617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6180242201) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3617^2) : False := by
  apply PowerfulCofactorCharts.exclude 3617 6180242201 61 [(-255,3608)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3617Form41.verified
end Cofactor3617
