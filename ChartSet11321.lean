import Form11321x64
namespace Cofactor11321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2888337735) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11321^2) : False := by
  apply PowerfulCofactorCharts.exclude 11321 2888337735 107 [(-3129,10880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11321Form64.verified
end Cofactor11321
