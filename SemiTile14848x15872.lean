import RootWindow14848
import RootWindow15872
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots14848 roots15872=true := by decide +kernel
theorem tile14848x15872 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 14848≤a) (ahi : a<15360) (dlo : 15872≤d) (dhi : d<16384) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup14848 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup15872 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
