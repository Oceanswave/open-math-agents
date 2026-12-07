import RootWindow5120
import RootWindow9216
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots5120 roots9216=true := by decide +kernel
theorem tile5120x9216 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 5120≤a) (ahi : a<5632) (dlo : 9216≤d) (dhi : d<9728) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup5120 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup9216 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
