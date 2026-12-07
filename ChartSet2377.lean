import Form2377x21
namespace Cofactor2377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8176203896) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2377^2) : False := by
  apply PowerfulCofactorCharts.exclude 2377 8176203896 49 [(-1495,1848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2377Form21.verified
end Cofactor2377
