import Form16417x64
namespace Cofactor16417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2254457065) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16417^2) : False := by
  apply PowerfulCofactorCharts.exclude 16417 2254457065 129 [(-8225,14208)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16417Form64.verified
end Cofactor16417
