import Mathlib
namespace PowerfulEuclid.ClassForms
abbrev Code:=ℕ×ℕ×Bool

/-- The coefficients of the form are (a, ±2k, c). Boundary representatives have positive middle coefficient. -/
def Reduced (m a k c:ℕ) (negative:Bool):Prop:=
    0<a ∧ 2*k≤a ∧ a≤c ∧ a*c=m+k^2 ∧ a.Coprime ((2*k).gcd c) ∧
      (negative=true → 0<k ∧ 2*k<a ∧ a<c)

def signs (a k c:ℕ):List Code:=
  if 0<k ∧ 2*k<a ∧ a<c then [(a,k,false),(a,k,true)] else [(a,k,false)]

def row (m a k:ℕ):List Code:=
  let s:=m+k^2
  let c:=s/a
  if 0<a ∧ s%a=0 ∧ a≤c ∧ a.Coprime ((2*k).gcd c) then signs a k c else []

def forms (m:ℕ):List Code:=
  (List.range (Nat.sqrt (4*m/3)+1)).flatMap fun a=>
    (List.range (a/2+1)).flatMap (row m a)

theorem reduced_bound {m a k c:ℕ} {negative:Bool} (h:Reduced m a k c negative):a≤Nat.sqrt (4*m/3):=by
  obtain ⟨_,small,ord,disc,_,_⟩:=h
  have l:4*k^2≤a^2:=by nlinarith only [Nat.pow_le_pow_left small 2]
  have r:=Nat.mul_le_mul_left a ord
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  nlinarith only [l,r,disc]

theorem signs_iff {a k c u v:ℕ} {d:Bool}:
    (u,v,d)∈signs a k c ↔ u=a ∧ v=k ∧ (d=true → 0<k ∧ 2*k<a ∧ a<c):=by
  unfold signs
  split <;> rename_i e <;> cases d <;> simp [e,Prod.mk.injEq]

theorem forms_spec {m a k:ℕ} {d:Bool}:
    (a,k,d)∈forms m ↔ ∃c:ℕ,Reduced m a k c d:=by
  constructor
  · intro h
    obtain ⟨u,hu,rest⟩:=List.mem_flatMap.mp h
    obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp rest
    dsimp only [row] at hit
    split at hit
    · rename_i ok
      obtain ⟨rfl,rfl,sign⟩:=signs_iff.mp hit
      obtain ⟨ap,div,ord,co⟩:=ok
      refine ⟨(m+k^2)/a,ap,?_,ord,?_,co,sign⟩
      · have kfit:=List.mem_range.mp hi;omega
      · exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero div)
    · simp at hit
  · rintro ⟨c,h⟩
    have cap:=reduced_bound h
    obtain ⟨pos,mid,ord,disc,co,sign⟩:=h
    have dv:a∣m+k^2:=⟨c,disc.symm⟩
    have eq:(m+k^2)/a=c:=by rw [←disc,Nat.mul_div_cancel_left _ pos]
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩⟩
    unfold row
    rw [if_pos ⟨pos,Nat.mod_eq_zero_of_dvd dv,eq ▸ ord,eq ▸ co⟩,eq]
    exact signs_iff.mpr ⟨rfl,rfl,sign⟩

def count (m:ℕ):ℕ:=(forms m).toFinset.card

theorem counted_spec {m a k:ℕ} {d:Bool}:
    (a,k,d)∈(forms m).toFinset ↔ ∃c:ℕ,Reduced m a k c d:=by
  rw [List.mem_toFinset,forms_spec]
#print axioms reduced_bound
#print axioms forms_spec
end PowerfulEuclid.ClassForms

