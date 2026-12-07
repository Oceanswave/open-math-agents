import RootWindow11776
import RootWindow22016
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : tile roots11776 roots22016=true := by decide +kernel
theorem tile11776x22016 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1) (alo : 11776≤a) (ahi : a<12288) (dlo : 22016≤d) (dhi : d<22528) : Excludes (a*d) (a*d) := by
  obtain ⟨A,ha,rfl⟩:=lookup11776 ap am alo ahi
  obtain ⟨D,hd,rfl⟩:=lookup22016 dp dm dlo dhi
  exact tile_sound run ha hd ap dp lt large shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
