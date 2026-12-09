import LocalTrace
namespace PrimeFourthUniversal.Cross.Net.Local
private def extSize : ℕ→ℕ→ℕ×ℕ
  | 0,s=>(0,s)
  | n+1,s=>
    let b:=s%256
    if b=255 then let (more,t):=extSize n (s>>>8);(255+more,t) else (b,s>>>8)
private def extra (n s:ℕ):ℕ×ℕ:=
  if n<15 then (n,s) else let (m,t):=extSize 512 s;(15+m,t)
private def repeatBytes (s bytes needed:ℕ):ℕ:=
  let low:=2^(8*needed)
  if needed≤bytes then s%low else
    let radix:=2^(8*bytes)
    (s*((radix^((needed+bytes-1)/bytes)-1)/(radix-1)))%low
private def unpackTokens : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,_,out=>out
  | n+1,s,pos,out=>
    let token:=s%256
    let (lit,rest):=extra (token/16) (s>>>8)
    let shift:=8*lit
    let payload:=out+((rest%2^shift)<<<(8*pos))
    let cur:=pos+lit
    if n=0 then payload else
      let after:=rest>>>shift
      let offset:=after%65536
      let (len,next):=extra (token%16) (after>>>16)
      let m:=len+4
      let copied:=repeatBytes (payload>>>(8*(cur-offset))) offset m
      unpackTokens n next (cur+m) (payload+(copied<<<(8*cur)))
def unpackLZ4 (tokens s:ℕ):ℕ:=unpackTokens tokens s 0 0
end PrimeFourthUniversal.Cross.Net.Local
