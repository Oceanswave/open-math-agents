import RootWindow16384
import RootWindow20992
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots16384 roots20992=true := by decide +kernel
theorem tile16384x20992 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 16384≤a) (ahi : a<16896) (dlo : 20992≤d) (dhi : d<21504) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup16384 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup20992 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
