import RootWindow1536
import RootWindow14848
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots1536 roots14848=true := by decide +kernel
theorem tile1536x14848 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 1536≤a) (ahi : a<2048) (dlo : 14848≤d) (dhi : d<15360) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup1536 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup14848 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
