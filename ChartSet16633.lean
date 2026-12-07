import Form16633x72
namespace Cofactor16633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2234896640) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16633^2) : False := by
  apply PowerfulCofactorCharts.exclude 16633 2234896640 129 [(-6265,15408)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16633Form72.verified
end Cofactor16633
