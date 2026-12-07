import Form10369x63
namespace Cofactor10369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3062526942) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10369^2) : False := by
  apply PowerfulCofactorCharts.exclude 10369 3062526942 102 [(-2431,10080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10369Form63.verified
end Cofactor10369
