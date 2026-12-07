import NetworkRead
namespace PrimeFourthUniversal.Cross.Net.Code
open PrimeFourthWindows
abbrev Op := ℕ×ℕ×ℤ×ℕ×ℤ
def expand (at_ n : ℕ) : List (ℕ×Op) → List (Option Op)
  | [] => List.replicate (n-at_) none
  | (j,v)::vs => List.replicate (j-at_) none ++ some v::expand (j+1) n vs

def slide (w : ℕ) (d : ℤ) (x : ℕ) :=
  if 0≤d then move w d.toNat x else capWord (x >>> (-d).toNat) w
def eval (state : Array ℕ) : Option Op→ℕ
  | none => 0
  | some (w,a,x,b,y) => capWord (unionWord (slide w x (state[a]?.getD 0)) (slide w y (state[b]?.getD 0))) w
def step (state : List ℕ) (ops : List (Option Op)) :=
  let old:=state.toArray
  ops.map (eval old)
def run (ops : List (List (Option Op))) (target : ℕ) := val (ops.foldl step [1]) target

def program (f : Frame) (old : Layer) :=
  f.1.mapIdx fun j e =>
    let w:=select f.2.2 j
    if w.2=0 then none else some (w.2,e.1,((select old e.1).1:ℤ)-w.1,e.2.1,((select old e.2.1).1:ℤ)+e.2.2-w.1)
def emit : List Frame → Layer → List (List (Option Op))
  | [],_ => []
  | f::fs,old => program f old::emit fs f.2.2

private theorem slide_eq (w a l x : ℕ) : slide w ((a:ℤ)-l) x=Top.inject l w a x := by
  by_cases ge : l≤a
  · simp only [slide,Top.inject,if_pos ge,if_pos (show (0:ℤ)≤(a:ℤ)-l by omega)]
    congr 1;omega
  · simp only [slide,Top.inject,if_neg ge,if_neg (show ¬(0:ℤ)≤(a:ℤ)-l by omega)]
    congr 2;omega

private theorem next_eq (f : Frame) (old : Layer) (xs : List ℕ) :
    step xs (program f old)=next f.1 f.2.2 old xs := by
  apply List.ext_getElem
  · simp [step,program,next]
  · intro i hi hj
    have inside : i<f.1.length := by simpa [next] using hj
    simp only [step,program,next,List.getElem_map,List.getElem_mapIdx]
    by_cases zero : (select f.2.2 i).2=0
    · simp [zero,eval,combine]
    · simp only [if_neg zero,eval,combine,read,Nat.cast_add,List.getElem?_toArray,val]
      rw [slide_eq,←Int.natCast_add,slide_eq]
      rfl

theorem run_eq (fs : List Frame) (target : ℕ) : run (emit fs root) target=val (words fs) target := by
  have same (ls : List Frame) (win : Layer) (xs : List ℕ) :
      (emit ls win).foldl step xs=(ls.foldl (fun (a : List ℕ×Layer) f => (next f.1 f.2.2 a.2 a.1,f.2.2)) (xs,win)).1 := by
    induction ls generalizing win xs with
    | nil => rfl
    | cons f ls ih => simp only [emit,List.foldl_cons,next_eq,ih]
  exact congrArg (fun xs=>val xs target) (same fs root [1])
end PrimeFourthUniversal.Cross.Net.Code
