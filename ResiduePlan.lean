import WindowNetwork
import ProjectRows
namespace PrimeFourthUniversal.Cross.Net
open PrimeFourthCover.Moving
abbrev Frame := Circuit×Layer×Layer
def hull (a b : Box) : Box :=
  if a.2=0 then b else if b.2=0 then a else (min a.1 b.1,max (a.1+a.2) (b.1+b.2)-min a.1 b.1)
def backShift (d : ℕ) (w : Box) : Box := (w.1-d,w.1+w.2-d-(w.1-d))
def circuit (K M d : ℕ) : Circuit :=
  let size:=(K+1)*M
  (List.range size).map fun x =>
    (x,if x/M=0 then size else (x/M-1)*M+Project.previous M d (x%M),Project.shift M d (x%M))
def spread (edges : Circuit) (space : Layer) : Layer :=
  let a:=space.toArray
  edges.map fun e => hull (a[e.1]?.getD (0,0)) (translated e.2.2 (a[e.2.1]?.getD (0,0)))
def root : Layer := [(0,1)]
def spaces (K M : ℕ) : List ℕ → Layer → List (ℕ×Circuit×Layer)
  | [],_ => []
  | d::ds,s =>
    let c:=circuit K M d
    let t:=spread c s
    (d,c,t)::spaces K M ds t
def restrict (K M d : ℕ) (space win : Layer) : Layer :=
  let a:=win.toArray
  space.mapIdx fun x box =>
    let j:=x/M
    let u:=d+x%M
    let child:=if j=K then (0,0) else (a[((j+1)*M+u%M)]?.getD (0,0))
    meet box (hull (a[x]?.getD (0,0)) (backShift (u/M) child))
def plan (K M : ℕ) (goal : Layer) : List (ℕ×Circuit×Layer) → Layer → Layer×List Frame
  | [],old => (goal,[])
  | (d,e,s)::ss,old =>
    let g:=plan K M goal ss s
    (restrict K M d old g.1,(e,s,g.1)::g.2)
def terminal (K M L R r : ℕ) : Layer := (List.range ((K+1)*M)).map fun x =>
  if x=K*M+r then (Project.width M L r,Project.width M R r-Project.width M L r) else (0,0)
def notes (K M L R r : ℕ) (ds : List ℕ) := (plan K M (terminal K M L R r) (spaces K M ds root) root).2
def words (fs : List Frame) := (fs.foldl (fun (a : List ℕ×Layer) f =>
  (next f.1 f.2.2 a.2 a.1,f.2.2)) ([1],root)).1
def output (K M L R r : ℕ) (ds : List ℕ) := val (words (notes K M L R r ds)) (K*M+r)
def auditAll : List Frame → Layer → Layer → Bool
  | [],_,_ => true
  | (c,sp,win)::fs,old,w => check c old w sp win && auditAll fs sp win
def residueWord (M j k L R t : ℕ) :=
  let r:=(L+t)%M
  PrimeFourthWindows.unionWord (output j M L R r FullCountInput.inputs) (output k M L R r FullCountInput.inputs)
end PrimeFourthUniversal.Cross.Net
