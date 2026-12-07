import Form929x20
namespace Cofactor929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 15295394815) (cop : x.Coprime y) (eq : x^4+y^4=b^3*929^2) : False := by
  apply PowerfulCofactorCharts.exclude 929 15295394815 31 [(-129,920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor929Form20.verified
end Cofactor929
