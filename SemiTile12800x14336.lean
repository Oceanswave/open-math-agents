import RootWindow12800
import RootWindow14336
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots12800 roots14336=true := by decide +kernel
theorem tile12800x14336 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 12800≤a) (ahi : a<13312) (dlo : 14336≤d) (dhi : d<14848) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup12800 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup14336 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
