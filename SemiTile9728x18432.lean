import RootWindow9728
import RootWindow18432
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots9728 roots18432=true := by decide +kernel
theorem tile9728x18432 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 9728≤a) (ahi : a<10240) (dlo : 18432≤d) (dhi : d<18944) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup9728 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup18432 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
