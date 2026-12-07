import Form10729x27
namespace Cofactor10729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2993631483) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10729^2) : False := by
  apply PowerfulCofactorCharts.exclude 10729 2993631483 104 [(-9271,5400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10729Form27.verified
end Cofactor10729
