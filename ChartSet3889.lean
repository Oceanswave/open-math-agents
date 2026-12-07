import Form3889x17
namespace Cofactor3889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5888606567) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3889^2) : False := by
  apply PowerfulCofactorCharts.exclude 3889 5888606567 63 [(-3311,2040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3889Form17.verified
end Cofactor3889
