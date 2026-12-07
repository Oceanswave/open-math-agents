import Form4817x41
namespace Cofactor4817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5105677787) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4817^2) : False := by
  apply PowerfulCofactorCharts.exclude 4817 5105677787 70 [(-1455,4592)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4817Form41.verified
end Cofactor4817
