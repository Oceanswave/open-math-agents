import Form11497x36
namespace Cofactor11497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2858784904) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11497^2) : False := by
  apply PowerfulCofactorCharts.exclude 11497 2858784904 108 [(-8905,7272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11497Form36.verified
end Cofactor11497
