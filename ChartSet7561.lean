import Form7561x44
namespace Cofactor7561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3780231027) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7561^2) : False := by
  apply PowerfulCofactorCharts.exclude 7561 3780231027 87 [(-3689,6600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7561Form44.verified
end Cofactor7561
