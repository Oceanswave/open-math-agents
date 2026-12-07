import Form11969x65
namespace Cofactor11969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2783124213) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11969^2) : False := by
  apply PowerfulCofactorCharts.exclude 11969 2783124213 110 [(-3519,11440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11969Form65.verified
end Cofactor11969
