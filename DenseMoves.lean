import SegmentRead
namespace PrimeFourthUniversal.Cross.Net.Dense
open Code PrimeFourthWindows

def unpack : List Bool → List ℕ → List ℕ
  | [],_=>[]
  | false::bs,xs=>0::unpack bs xs
  | true::bs,xs=>xs.headD 0::unpack bs xs.tail

def remap : List Bool → ℕ → Option ℕ
  | [],_=>none
  | b::_,0=>if b then some 0 else none
  | b::bs,j+1=>(remap bs j).map (fun q => if b then q+1 else q)

private theorem slot (xs : List ℕ) (mask : List Bool) (j : ℕ) :
    val (unpack mask xs) j=((remap mask j).map (val xs)).getD 0 := by
  induction mask generalizing xs j with
  | nil => cases j <;> simp [unpack,remap,val]
  | cons b bs ih =>
    cases b <;> cases j with
    | zero=>cases xs <;> rfl
    | succ j=>
      simp only [unpack,remap,val,List.getElem?_cons_succ]
      first | exact ih xs j | skip
      first | exact ih xs.tail j | skip
      first | rw [show (unpack bs xs)[j]?.getD 0= _ from ih xs j] | rw [show (unpack bs xs.tail)[j]?.getD 0= _ from ih xs.tail j]
      cases h:remap bs j <;> cases xs <;> simp [h,val]

def lookup (s : List Bool) (j : ℕ) := ((remap s j).map (·+1)).getD 0
private theorem lookup_ok (xs : List ℕ) (mask : List Bool) (j : ℕ) :
    ((0::xs).toArray[lookup mask j]?.getD 0)=val (unpack mask xs) j := by
  rw [slot];unfold lookup
  cases h:remap mask j <;> simp [h,val]

def translate (mask : List Bool) (v : Op) : Op :=
  (v.1,lookup mask v.2.1,v.2.2.1,lookup mask v.2.2.2.1,v.2.2.2.2)
def codes (mask : List Bool) (ops : List (Option Op)) := (ops.filterMap id).map (translate mask)
def flags (ops : List (Option Op)) := ops.map Option.isSome
def step (xs : List ℕ) (ops : List Op) :=
  let state:=(0::xs).toArray
  ops.map fun o=>eval state (some o)

private theorem eval_eq (mask : List Bool) (xs : List ℕ) (o : Op) :
    eval (0::xs).toArray (some (translate mask o))=eval (unpack mask xs).toArray (some o) := by
  obtain ⟨w,a,i,b,j⟩:=o
  simp only [translate,eval]
  rw [lookup_ok,lookup_ok]
  simp only [val,List.getElem?_toArray]

theorem advance (mask : List Bool) (xs : List ℕ) (ops : List (Option Op)) :
    unpack (flags ops) (step xs (codes mask ops))=Code.step (unpack mask xs) ops := by
  induction ops with
  | nil => rfl
  | cons a ls ih =>
    cases a with
    | none => simp [flags,codes,step,Code.step,unpack,eval] at ih ⊢;exact ih
    | some o =>
      simp only [flags,codes,step,Code.step,List.map_cons,List.filterMap_cons_some,List.filterMap_cons,
        id_eq,Option.isSome_some,List.headD_cons,List.tail_cons,unpack,eval_eq] at ih ⊢
      exact congrArg (List.cons _) ih
end PrimeFourthUniversal.Cross.Net.Dense

