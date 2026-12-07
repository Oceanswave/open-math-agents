import Form6521x11
namespace Cofactor6521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4172167166) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6521^2) : False := by
  apply PowerfulCofactorCharts.exclude 6521 4172167166 81 [(-6279,1760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6521Form11.verified
end Cofactor6521
