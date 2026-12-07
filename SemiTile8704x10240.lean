import RootWindow8704
import RootWindow10240
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots8704 roots10240=true := by decide +kernel
theorem tile8704x10240 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 8704≤a) (ahi : a<9216) (dlo : 10240≤d) (dhi : d<10752) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup8704 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup10240 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
