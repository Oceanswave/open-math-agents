import Form11177x19
namespace Cofactor11177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2913092893) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11177^2) : False := by
  apply PowerfulCofactorCharts.exclude 11177 2913092893 106 [(-10455,3952)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11177Form19.verified
end Cofactor11177
