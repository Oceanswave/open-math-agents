import Form11953x17
namespace Cofactor11953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2785607275) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11953^2) : False := by
  apply PowerfulCofactorCharts.exclude 11953 2785607275 110 [(-11375,3672)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11953Form17.verified
end Cofactor11953
