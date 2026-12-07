import RootWindow15872
import RootWindow16896
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots15872 roots16896=true := by decide +kernel
theorem tile15872x16896 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 15872≤a) (ahi : a<16384) (dlo : 16896≤d) (dhi : d<17408) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup15872 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup16896 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
