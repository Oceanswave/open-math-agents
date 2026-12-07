import Form16649x32
namespace Cofactor16649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2233464559) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16649^2) : False := by
  apply PowerfulCofactorCharts.exclude 16649 2233464559 130 [(-14601,8000)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16649Form32.verified
end Cofactor16649
