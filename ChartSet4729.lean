import Form4729x45
namespace Cofactor4729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5168822578) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4729^2) : False := by
  apply PowerfulCofactorCharts.exclude 4729 5168822578 69 [(-679,4680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4729Form45.verified
end Cofactor4729
