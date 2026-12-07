import SemiBucket47104w1024
import SemiBucket30720w2048
import SemiBucket32768w2048
import SemiBucket34816w2048
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass30720 : tile bucket30720w2048 bucket47104w1024=true:=by decide +kernel
theorem strip30720x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:30720≤a) (r:a<32768) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose30720w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass30720 hx hy ap dp lt big shape
private theorem pass32768 : tile bucket32768w2048 bucket47104w1024=true:=by decide +kernel
theorem strip32768x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:32768≤a) (r:a<34816) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose32768w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass32768 hx hy ap dp lt big shape
private theorem pass34816 : tile bucket34816w2048 bucket47104w1024=true:=by decide +kernel
theorem strip34816x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:34816≤a) (r:a<36864) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose34816w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass34816 hx hy ap dp lt big shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
