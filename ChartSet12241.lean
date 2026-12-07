import Form12241x55
namespace Cofactor12241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2741741900) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12241^2) : False := by
  apply PowerfulCofactorCharts.exclude 12241 2741741900 111 [(-6191,10560)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12241Form55.verified
end Cofactor12241
