import Form2969x37
namespace Cofactor2969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7049598277) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2969^2) : False := by
  apply PowerfulCofactorCharts.exclude 2969 7049598277 55 [(-231,2960)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2969Form37.verified
end Cofactor2969
