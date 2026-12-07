import Form16729x40
namespace Cofactor16729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2226338416) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16729^2) : False := by
  apply PowerfulCofactorCharts.exclude 16729 2226338416 130 [(-13529,9840)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16729Form40.verified
end Cofactor16729
