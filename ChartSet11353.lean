import Form11353x52
namespace Cofactor11353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2882907729) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11353^2) : False := by
  apply PowerfulCofactorCharts.exclude 11353 2882907729 107 [(-5945,9672)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11353Form52.verified
end Cofactor11353
