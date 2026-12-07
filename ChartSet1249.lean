import Form1249x15
namespace Cofactor1249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 12556334464) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1249^2) : False := by
  apply PowerfulCofactorCharts.exclude 1249 12556334464 36 [(-799,960)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1249Form15.verified
end Cofactor1249
