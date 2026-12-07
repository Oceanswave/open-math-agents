import Form10193x28
namespace Cofactor10193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3097679523) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10193^2) : False := by
  apply PowerfulCofactorCharts.exclude 10193 3097679523 101 [(-8625,5432)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10193Form28.verified
end Cofactor10193
