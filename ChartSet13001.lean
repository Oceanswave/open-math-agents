import Form13001x76
namespace Cofactor13001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2633823463) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13001^2) : False := by
  apply PowerfulCofactorCharts.exclude 13001 2633823463 115 [(-1449,12920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13001Form76.verified
end Cofactor13001
