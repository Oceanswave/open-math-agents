import Form17657x76
namespace Cofactor17657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2147632115) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17657^2) : False := by
  apply PowerfulCofactorCharts.exclude 17657 2147632115 133 [(-6105,16568)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17657Form76.verified
end Cofactor17657
