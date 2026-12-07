import Form6473x43
namespace Cofactor6473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4192767333) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6473^2) : False := by
  apply PowerfulCofactorCharts.exclude 6473 4192767333 81 [(-2775,5848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6473Form43.verified
end Cofactor6473
