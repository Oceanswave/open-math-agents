import SemiprimeDiagonalPruning
namespace PowerfulEuclid.CongruentFilter

def possibleDistinct (m:ℕ) (W:Weights):Bool:=
  let as:=(squareClasses m W.a).eraseDups
  let bs:=(squareClasses m W.b).eraseDups
  let cs:=(squareClasses m W.c).eraseDups
  let ds:=(squareClasses m W.d).eraseDups
  as.any fun u=>bs.any fun v=>
    decide ((u≠0 ∨ v≠0) ∧ (m≠8 ∨ (u+v)%2=1)) &&
      ds.contains ((u+v)%m) && cs.any (fun c=>(u+c)%m==v)

theorem possible_distinct_iff (m:ℕ) (W:Weights):possibleDistinct m W=true ↔ locallyPossible m W=true:=by
  simp only [possibleDistinct,locallyPossible,List.any_eq_true,List.contains_iff_mem,List.mem_eraseDups,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  aesop

def checkedConcentration (b q:ℕ):Bool:=(kernelWeights (2*b)).all fun W=>
  (principalWeights b).contains W || !possibleDistinct 8 W || !possibleDistinct q W

theorem checked_concentration {b q:ℕ} (h:checkedConcentration b q=true):concentrated b q=true:=by
  apply List.all_eq_true.mpr
  intro W mem
  have hit:=List.all_eq_true.mp h W mem
  have equality (m:ℕ):possibleDistinct m W=locallyPossible m W:=Bool.eq_iff_iff.mpr (possible_distinct_iff m W)
  rw [equality,equality] at hit
  simp only [Bool.or_eq_true] at hit ⊢
  tauto

#print axioms checked_concentration
end PowerfulEuclid.CongruentFilter

