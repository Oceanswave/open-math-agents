import Form2473x13
namespace Cofactor2473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7963214671) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2473^2) : False := by
  apply PowerfulCofactorCharts.exclude 2473 7963214671 50 [(-2135,1248)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2473Form13.verified
end Cofactor2473
