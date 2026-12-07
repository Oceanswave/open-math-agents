import Form10657x64
namespace Cofactor10657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3007099907) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10657^2) : False := by
  apply PowerfulCofactorCharts.exclude 10657 3007099907 104 [(-2465,10368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10657Form64.verified
end Cofactor10657
