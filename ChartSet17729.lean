import Form17729x40
namespace Cofactor17729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2141813612) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17729^2) : False := by
  apply PowerfulCofactorCharts.exclude 17729 2141813612 134 [(-14529,10160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17729Form40.verified
end Cofactor17729
