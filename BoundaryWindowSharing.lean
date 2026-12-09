import SplitBoundaryWindows
namespace FourthKernel.RunStatistics
open PrimeFourthUniversal.Cross
private theorem entry_same (s w K J:ℕ) (ds:List ℕ) (i:ℕ) (hk:i≤K) (hj:i≤J):
    (table s w K ds)[i]?=(table s w J ds)[i]?:=by
  induction ds generalizing i with
  | nil=>
    cases i with
    | zero=>rfl
    | succ i=>simp [table,List.getElem?_replicate,show i<K by omega,show i<J by omega]
  | cons d ds ih=>
    let a:=table s w K ds
    let b:=table s w J ds
    have al:a.length=K+1:=table_size .. 
    have bl:b.length=J+1:=table_size ..
    have pair (t:ℕ) (k:t≤K) (j:t≤J):a[t]'(by omega)=b[t]'(by omega):=by
      have e:=ih t k j
      change a[t]?=b[t]? at e
      simpa only [List.getElem?_eq_getElem (by omega : t<a.length),List.getElem?_eq_getElem (by omega : t<b.length),Option.some.injEq] using e
    change (a.zipWith _ (_::a))[i]?=(b.zipWith _ (_::b))[i]?
    rw [List.getElem?_eq_getElem (by simp;omega),List.getElem?_eq_getElem (by simp;omega)]
    simp only [List.getElem_zipWith,Option.some.injEq]
    rw [pair i hk hj]
    cases i with
    | zero=>rfl
    | succ i=>simp only [List.getElem_cons_succ];rw [pair i (by omega) (by omega)]

theorem shared_low (K J j lo w:ℕ) (hk:j≤K) (hj:j≤J):
    lowWindow K j lo w=lowWindow J j lo w:=by
  unfold lowWindow
  split <;> rw [entry_same _ _ K J _ j hk hj]
#print axioms shared_low
end FourthKernel.RunStatistics
