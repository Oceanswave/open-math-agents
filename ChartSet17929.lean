import Form17929x48
namespace Cofactor17929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2125855737) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17929^2) : False := by
  apply PowerfulCofactorCharts.exclude 17929 2125855737 134 [(-13321,12000)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17929Form48.verified
end Cofactor17929
