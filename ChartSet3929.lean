import Form3929x35
namespace Cofactor3929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5848571656) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3929^2) : False := by
  apply PowerfulCofactorCharts.exclude 3929 5848571656 63 [(-1479,3640)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3929Form35.verified
end Cofactor3929
