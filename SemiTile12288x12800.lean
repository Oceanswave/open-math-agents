import RootWindow12288
import RootWindow12800
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots12288 roots12800=true := by decide +kernel
theorem tile12288x12800 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 12288≤a) (ahi : a<12800) (dlo : 12800≤d) (dhi : d<13312) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup12288 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup12800 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
