import Form2297x19
namespace Cofactor2297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8364959404) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2297^2) : False := by
  apply PowerfulCofactorCharts.exclude 2297 8364959404 48 [(-1575,1672)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2297Form19.verified
end Cofactor2297
