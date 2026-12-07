import Form11657x29
namespace Cofactor11657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2832565557) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11657^2) : False := by
  apply PowerfulCofactorCharts.exclude 11657 2832565557 108 [(-9975,6032)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11657Form29.verified
end Cofactor11657
