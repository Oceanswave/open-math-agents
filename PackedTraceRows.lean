import PackedTraceBlocks
namespace PrimeFourthUniversal.Cross.Net.Local
private def varint : ℕ→ℕ→ℕ×ℕ
  | 0,s=>(s%128,s>>>8)
  | k+1,s=>let x:=s%256; if x<128 then (x,s>>>8) else
      let (v,rest):=varint k (s>>>8);(x%128+128*v,rest)
private def deltaList : ℕ→ℕ→ℕ→List ℕ×ℕ
  | 0,s,_=>([],s)
  | k+1,s,old=>
    let (d,t):=varint 6 s
    let v:=if d%2=0 then old+d/2 else old-(d/2+1)
    let (xs,rest):=deltaList k t v
    (v::xs,rest)
private def combineNotes : List ℕ→List ℕ→List ℕ→List ℕ→List ℕ→List Note
  | x::xs,l::ls,n::ns,a::as_,b::bs=>((x,(l,n)),a,b)::combineNotes xs ls ns as_ bs
  | _,_,_,_,_=>[]
private def parseRows : ℕ→ℕ→List (List Note)
  | 0,_=>[]
  | k+1,s=>
    let (n,t):=varint 5 s
    let (xs,t):=deltaList n t 0
    let (lo,t):=deltaList n t 0
    let (len,t):=deltaList n t 0
    let (a,t):=deltaList n t 0
    let (b,t):=deltaList n t 0
    combineNotes xs lo len a b :: parseRows k t
def unpackRounds (rows tokens data:ℕ):List (List Note):=parseRows rows (unpackLZ4 tokens data)
end PrimeFourthUniversal.Cross.Net.Local
