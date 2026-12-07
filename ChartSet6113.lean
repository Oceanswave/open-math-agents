import Form6113x28
namespace Cofactor6113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4355803075) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6113^2) : False := by
  apply PowerfulCofactorCharts.exclude 6113 4355803075 79 [(-4545,4088)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6113Form28.verified
end Cofactor6113
