import SemiBucket46080w1024
import SemiBucket0w2048
import SemiBucket2048w2048
import SemiBucket4096w2048
import SemiBucket6144w2048
import SemiBucket8192w2048
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass0 : tile bucket0w2048 bucket46080w1024=true:=by decide +kernel
theorem strip0x46080 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:0≤a) (r:a<2048) (dl:46080≤d) (dr:d<47104) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose0w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose46080w1024 dp dm dl dr
  exact tile_sound pass0 hx hy ap dp lt big shape
private theorem pass2048 : tile bucket2048w2048 bucket46080w1024=true:=by decide +kernel
theorem strip2048x46080 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:2048≤a) (r:a<4096) (dl:46080≤d) (dr:d<47104) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose2048w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose46080w1024 dp dm dl dr
  exact tile_sound pass2048 hx hy ap dp lt big shape
private theorem pass4096 : tile bucket4096w2048 bucket46080w1024=true:=by decide +kernel
theorem strip4096x46080 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:4096≤a) (r:a<6144) (dl:46080≤d) (dr:d<47104) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose4096w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose46080w1024 dp dm dl dr
  exact tile_sound pass4096 hx hy ap dp lt big shape
private theorem pass6144 : tile bucket6144w2048 bucket46080w1024=true:=by decide +kernel
theorem strip6144x46080 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:6144≤a) (r:a<8192) (dl:46080≤d) (dr:d<47104) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose6144w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose46080w1024 dp dm dl dr
  exact tile_sound pass6144 hx hy ap dp lt big shape
private theorem pass8192 : tile bucket8192w2048 bucket46080w1024=true:=by decide +kernel
theorem strip8192x46080 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:8192≤a) (r:a<10240) (dl:46080≤d) (dr:d<47104) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose8192w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose46080w1024 dp dm dl dr
  exact tile_sound pass8192 hx hy ap dp lt big shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
