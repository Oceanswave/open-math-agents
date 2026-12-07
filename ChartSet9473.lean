import Form9473x8
namespace Cofactor9473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3252715977) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9473^2) : False := by
  apply PowerfulCofactorCharts.exclude 9473 3252715977 98 [(-9345,1552)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9473Form8.verified
end Cofactor9473
