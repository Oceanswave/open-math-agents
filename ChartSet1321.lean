import Form1321x5
namespace Cofactor1321
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 12095837842) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1321^2) : False := by
  apply PowerfulCofactorCharts.exclude 1321 12095837842 37 [(-1271,360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1321Form5.verified
end Cofactor1321
