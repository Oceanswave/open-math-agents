import RootWindow6656
import RootWindow11264
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots6656 roots11264=true := by decide +kernel
theorem tile6656x11264 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 6656≤a) (ahi : a<7168) (dlo : 11264≤d) (dhi : d<11776) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup6656 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup11264 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
