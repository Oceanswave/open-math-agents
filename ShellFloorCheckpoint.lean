import ShellFloorCheck
namespace MinkowskiSeparation.ShellSearch
def advance : ℕ→List Box→List Box
  | 0,ss=>ss
  | t+1,ss=>advance t (next (next ss))
theorem advances (t e:ℕ) : advance t (layer (2*e))=layer (2*(e+t)):=by
  induction t generalizing e with
  | zero=>simp [advance]
  | succ t ih=>
    change advance t (next (next (layer (2*e))))=_
    rw [show next (next (layer (2*e)))=layer (2*(e+1)) by rw [Nat.mul_succ];rfl,ih]
    congr 2
    omega
end MinkowskiSeparation.ShellSearch

