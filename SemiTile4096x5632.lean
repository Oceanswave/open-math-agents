import RootWindow4096
import RootWindow5632
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots4096 roots5632=true := by decide +kernel
theorem tile4096x5632 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 4096≤a) (ahi : a<4608) (dlo : 5632≤d) (dhi : d<6144) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup4096 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup5632 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
