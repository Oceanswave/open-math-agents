import RootWindow7680
import RootWindow21504
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots7680 roots21504=true := by decide +kernel
theorem tile7680x21504 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 7680≤a) (ahi : a<8192) (dlo : 21504≤d) (dhi : d<22016) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup7680 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup21504 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
