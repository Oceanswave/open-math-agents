import Form17393x68
namespace Cofactor17393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2169309424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17393^2) : False := by
  apply PowerfulCofactorCharts.exclude 17393 2169309424 132 [(-8145,15368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17393Form68.verified
end Cofactor17393
