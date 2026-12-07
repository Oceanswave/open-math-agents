import RootWindow18944
import RootWindow19968
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots18944 roots19968=true := by decide +kernel
theorem tile18944x19968 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 18944≤a) (ahi : a<19456) (dlo : 19968≤d) (dhi : d<20480) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup18944 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup19968 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
