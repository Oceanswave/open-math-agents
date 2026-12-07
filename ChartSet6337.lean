import Form6337x36
namespace Cofactor6337
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4252542830) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6337^2) : False := by
  apply PowerfulCofactorCharts.exclude 6337 4252542830 80 [(-3745,5112)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6337Form36.verified
end Cofactor6337
