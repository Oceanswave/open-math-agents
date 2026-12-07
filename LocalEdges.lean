import LocalSources
namespace PrimeFourthUniversal.Cross.Net.Local
open PrimeFourthCover.Moving PrimeFourthChunks PrimeFourthWindows Code

private theorem indexed {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (i : ℕ) :
    v.2.testBit i=(decide (i<v.1.2.2) && model K M ds v.1.1 (v.1.2.1+i)) := by
  simpa [pull,test] using h (v.1.2.1+i)
private theorem zero {K M : ℕ} {ds : List ℕ} {v : Item} (h : Reliable K M ds v) (em : v.1.2.2=0) :
    v.2=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [indexed h,em]

def allowed (K M d : ℕ) (s : Layer) (dest a b : Meta) :=
  let e:=edge K M d dest.1
  decide (dest.1<(K+1)*M) && labelOK a e.1 && labelOK b e.2.1 &&
    permitted 0 (metaBox M s e.1) a.2 dest.2 &&
    permitted e.2.2 (metaBox M s e.2.1) b.2 dest.2

def update (K M d : ℕ) (dst : Meta) (a b : Item) : Item :=
  let e:=edge K M d dst.1
  (dst,capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2)

theorem update_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {dst : Meta} {a b : Item}
    (mp : 0<M) (bound : Bounds K ds s) (ha : Reliable K M ds a) (hb : Reliable K M ds b)
    (ok : allowed K M d s dst a.1 b.1=true) : Reliable K M (d::ds) (update K M d dst a b) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,labelOK] at ok
  obtain ⟨⟨⟨⟨inside_,la⟩,lb⟩,pa⟩,pb⟩:=ok
  intro q
  let e:=edge K M d dst.1
  have eq:=congrFun (congrFun (circuit_model K M d mp ds) dst.1) q
  simp only [rawNext,at_edge inside_,Option.map_some,Option.getD_some,gate] at eq
  change pull dst.2 (capWord (unionWord (read dst.2 a.1.2 0 a.2) (read dst.2 b.1.2 e.2.2 b.2)) dst.2.2) q=_
  by_cases left : dst.2.1≤q
  · simp only [pull,decide_eq_true left,Bool.true_and,cap_bit,unionWord_eq,Nat.testBit_or]
    by_cases right : q<dst.2.1+dst.2.2
    · have mem : Mem dst.2 q:=⟨left,right⟩
      have l:=correct_input mp bound ha la (zero ha) pa mem
      have r:=correct_input mp bound hb lb (zero hb) pb mem
      simp only [Nat.zero_le,decide_true,Bool.true_and,Nat.sub_zero] at l
      change ( _ && decide (q-dst.2.1<dst.2.2))=(test dst.2 q && model K M (d::ds) dst.1 q)
      rw [l,r,decide_eq_true (show q-dst.2.1<dst.2.2 by omega),Bool.and_true,show test dst.2 q=true from decide_eq_true ⟨left,right⟩,Bool.true_and,←eq]
    · have out : ¬q-dst.2.1<dst.2.2 := by omega
      simp [test,out,right,update]
  · simp [pull,test,left,update]

def previous (st : List Item) := (absent::st).toArray
def valueAt (st : Array Item) (j : ℕ) := st[j]?.getD absent
def execute (K M d : ℕ) (st : List Item) (ops : List Note) :=
  let a:=previous st
  ops.map fun z=>update K M d z.1 (valueAt a z.2.1) (valueAt a z.2.2)

def checkNotes (K M d : ℕ) (s : Layer) (old : List Meta) (ops : List Note) :=
  let a:=(absent.1::old).toArray
  ops.all fun z=>allowed K M d s z.1 (a[z.2.1]?.getD absent.1) (a[z.2.2]?.getD absent.1)

private theorem correspondence (st : List Item) (i : ℕ) :
    (pick st i).1=((absent.1::st.map Prod.fst).toArray[i]?.getD absent.1) := by
  simp only [pick,List.getElem?_toArray]
  rw [←List.map_cons (f:=Prod.fst),List.getElem?_map]
  cases (absent::st)[i]? <;> rfl

theorem new_good {K M d : ℕ} {ds : List ℕ} {s : Layer} {st : List Item} {ops : List Note}
    (mp : 0<M) (bound : Bounds K ds s) (before : Good K M ds st)
    (ok : checkNotes K M d s (st.map Prod.fst) ops=true) : Good K M (d::ds) (execute K M d st ops) := by
  intro v mem
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp mem
  have ck:=List.all_eq_true.mp ok _ zm
  change allowed K M d s z.1 _ _=true at ck
  rw [←correspondence,←correspondence] at ck
  exact update_good mp bound (selected before _) (selected before _) ck

theorem output_meta (K M d : ℕ) (st : List Item) (ops : List Note) :
    (execute K M d st ops).map Prod.fst=ops.map Prod.fst := by simp [execute,update,List.map_map,Function.comp_def]
end PrimeFourthUniversal.Cross.Net.Local

