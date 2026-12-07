import RootWindow3072
import RootWindow11776
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots3072 roots11776=true := by decide +kernel
theorem tile3072x11776 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 3072≤a) (ahi : a<3584) (dlo : 11776≤d) (dhi : d<12288) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup3072 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup11776 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
