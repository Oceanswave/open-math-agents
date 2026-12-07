import RootWindow3072
import RootWindow4096
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots3072 roots4096=true := by decide +kernel
theorem tile3072x4096 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 3072≤a) (ahi : a<3584) (dlo : 4096≤d) (dhi : d<4608) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup3072 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup4096 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
