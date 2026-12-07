import Form3433x27
namespace Cofactor3433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6399145212) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3433^2) : False := by
  apply PowerfulCofactorCharts.exclude 3433 6399145212 59 [(-1975,2808)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3433Form27.verified
end Cofactor3433
