import Form8969x35
namespace Cofactor8969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3373456790) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8969^2) : False := by
  apply PowerfulCofactorCharts.exclude 8969 3373456790 95 [(-6519,6160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8969Form35.verified
end Cofactor8969
