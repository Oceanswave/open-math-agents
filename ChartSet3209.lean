import Form3209x20
namespace Cofactor3209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6693573291) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3209^2) : False := by
  apply PowerfulCofactorCharts.exclude 3209 6693573291 57 [(-2409,2120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3209Form20.verified
end Cofactor3209
