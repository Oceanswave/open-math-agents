import RootWindow5120
import RootWindow5632
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots5120 roots5632=true := by decide +kernel
theorem tile5120x5632 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 5120≤a) (ahi : a<5632) (dlo : 5632≤d) (dhi : d<6144) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup5120 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup5632 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
