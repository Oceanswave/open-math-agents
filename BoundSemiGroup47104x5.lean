import SemiBucket47104w1024
import SemiBucket10240w2048
import SemiBucket12288w2048
import SemiBucket14336w2048
import SemiBucket16384w2048
import SemiBucket18432w2048
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass10240 : tile bucket10240w2048 bucket47104w1024=true:=by decide +kernel
theorem strip10240x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:10240≤a) (r:a<12288) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose10240w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass10240 hx hy ap dp lt big shape
private theorem pass12288 : tile bucket12288w2048 bucket47104w1024=true:=by decide +kernel
theorem strip12288x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:12288≤a) (r:a<14336) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose12288w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass12288 hx hy ap dp lt big shape
private theorem pass14336 : tile bucket14336w2048 bucket47104w1024=true:=by decide +kernel
theorem strip14336x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:14336≤a) (r:a<16384) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose14336w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass14336 hx hy ap dp lt big shape
private theorem pass16384 : tile bucket16384w2048 bucket47104w1024=true:=by decide +kernel
theorem strip16384x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:16384≤a) (r:a<18432) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose16384w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass16384 hx hy ap dp lt big shape
private theorem pass18432 : tile bucket18432w2048 bucket47104w1024=true:=by decide +kernel
theorem strip18432x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:18432≤a) (r:a<20480) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose18432w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass18432 hx hy ap dp lt big shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
