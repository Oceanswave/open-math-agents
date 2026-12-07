import RootWindow2048
import RootWindow7168
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots2048 roots7168=true := by decide +kernel
theorem tile2048x7168 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 2048≤a) (ahi : a<2560) (dlo : 7168≤d) (dhi : d<7680) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup2048 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup7168 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
