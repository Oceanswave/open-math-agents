import Form7393x47
namespace Cofactor7393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3837284773) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7393^2) : False := by
  apply PowerfulCofactorCharts.exclude 7393 3837284773 86 [(-2975,6768)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7393Form47.verified
end Cofactor7393
