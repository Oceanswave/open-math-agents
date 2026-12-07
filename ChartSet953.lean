import Form953x13
namespace Cofactor953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 15037509014) (cop : x.Coprime y) (eq : x^4+y^4=b^3*953^2) : False := by
  apply PowerfulCofactorCharts.exclude 953 15037509014 31 [(-615,728)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor953Form13.verified
end Cofactor953
