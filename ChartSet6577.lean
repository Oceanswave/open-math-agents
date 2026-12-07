import Form6577x4
namespace Cofactor6577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4148450762) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6577^2) : False := by
  apply PowerfulCofactorCharts.exclude 6577 4148450762 82 [(-6545,648)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6577Form4.verified
end Cofactor6577
