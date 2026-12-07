import Form8929x60
namespace Cofactor8929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3383524190) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8929^2) : False := by
  apply PowerfulCofactorCharts.exclude 8929 3383524190 95 [(-1729,8760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8929Form60.verified
end Cofactor8929
