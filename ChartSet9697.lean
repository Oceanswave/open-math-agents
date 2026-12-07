import Form9697x56
namespace Cofactor9697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3202429448) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9697^2) : False := by
  apply PowerfulCofactorCharts.exclude 9697 3202429448 99 [(-3425,9072)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9697Form56.verified
end Cofactor9697
