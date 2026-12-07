import RootWindow2048
import RootWindow20480
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots2048 roots20480=true := by decide +kernel
theorem tile2048x20480 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 2048≤a) (ahi : a<2560) (dlo : 20480≤d) (dhi : d<20992) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup2048 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup20480 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
