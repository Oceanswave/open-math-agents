import Form9337x11
namespace Cofactor9337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3284225195) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9337^2) : False := by
  apply PowerfulCofactorCharts.exclude 9337 3284225195 97 [(-9095,2112)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9337Form11.verified
end Cofactor9337
