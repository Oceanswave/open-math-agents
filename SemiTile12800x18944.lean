import RootWindow12800
import RootWindow18944
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots12800 roots18944=true := by decide +kernel
theorem tile12800x18944 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 12800≤a) (ahi : a<13312) (dlo : 18944≤d) (dhi : d<19456) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup12800 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup18944 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
