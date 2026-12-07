import RootWindow11776
import RootWindow14336
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots11776 roots14336=true := by decide +kernel
theorem tile11776x14336 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 11776≤a) (ahi : a<12288) (dlo : 14336≤d) (dhi : d<14848) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup11776 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup14336 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
