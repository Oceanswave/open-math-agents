import RootWindow8192
import RootWindow10752
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots8192 roots10752=true := by decide +kernel
theorem tile8192x10752 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 8192≤a) (ahi : a<8704) (dlo : 10752≤d) (dhi : d<11264) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup8192 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup10752 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
