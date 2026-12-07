import Form5521x36
namespace Cofactor5521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4661861172) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5521^2) : False := by
  apply PowerfulCofactorCharts.exclude 5521 4661861172 75 [(-2929,4680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5521Form36.verified
end Cofactor5521
