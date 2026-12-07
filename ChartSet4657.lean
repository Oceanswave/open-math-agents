import Form4657x39
namespace Cofactor4657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5221961623) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4657^2) : False := by
  apply PowerfulCofactorCharts.exclude 4657 5221961623 69 [(-1615,4368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4657Form39.verified
end Cofactor4657
