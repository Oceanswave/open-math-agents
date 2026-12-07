import SemiBucket47104w1024
import SemiBucket20480w2048
import SemiBucket22528w2048
import SemiBucket24576w2048
import SemiBucket26624w2048
import SemiBucket28672w2048
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem pass20480 : tile bucket20480w2048 bucket47104w1024=true:=by decide +kernel
theorem strip20480x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:20480≤a) (r:a<22528) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose20480w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass20480 hx hy ap dp lt big shape
private theorem pass22528 : tile bucket22528w2048 bucket47104w1024=true:=by decide +kernel
theorem strip22528x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:22528≤a) (r:a<24576) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose22528w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass22528 hx hy ap dp lt big shape
private theorem pass24576 : tile bucket24576w2048 bucket47104w1024=true:=by decide +kernel
theorem strip24576x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:24576≤a) (r:a<26624) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose24576w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass24576 hx hy ap dp lt big shape
private theorem pass26624 : tile bucket26624w2048 bucket47104w1024=true:=by decide +kernel
theorem strip26624x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:26624≤a) (r:a<28672) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose26624w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass26624 hx hy ap dp lt big shape
private theorem pass28672 : tile bucket28672w2048 bucket47104w1024=true:=by decide +kernel
theorem strip28672x47104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (l:28672≤a) (r:a<30720) (dl:47104≤d) (dr:d<48128) : Excludes (a*d) (a*d):=by
  obtain ⟨x,hx,rfl⟩:=choose28672w2048 ap am l r
  obtain ⟨y,hy,rfl⟩:=choose47104w1024 dp dm dl dr
  exact tile_sound pass28672 hx hy ap dp lt big shape
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
