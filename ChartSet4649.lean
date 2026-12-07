import Form4649x5
namespace Cofactor4649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5227950541) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4649^2) : False := by
  apply PowerfulCofactorCharts.exclude 4649 5227950541 69 [(-4599,680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4649Form5.verified
end Cofactor4649
