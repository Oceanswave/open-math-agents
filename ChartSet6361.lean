import Form6361x40
namespace Cofactor6361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4241839553) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6361^2) : False := by
  apply PowerfulCofactorCharts.exclude 6361 4241839553 80 [(-3161,5520)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6361Form40.verified
end Cofactor6361
