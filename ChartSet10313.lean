import Form10313x43
namespace Cofactor10313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3073603362) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10313^2) : False := by
  apply PowerfulCofactorCharts.exclude 10313 3073603362 102 [(-6615,7912)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10313Form43.verified
end Cofactor10313
