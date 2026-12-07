import Form18049x25
namespace Cofactor18049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2116422668) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18049^2) : False := by
  apply PowerfulCofactorCharts.exclude 18049 2116422668 135 [(-16799,6600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18049Form25.verified
end Cofactor18049
