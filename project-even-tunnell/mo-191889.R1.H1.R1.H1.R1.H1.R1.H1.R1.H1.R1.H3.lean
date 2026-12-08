import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Qin proved that if a prime p is 1 modulo 16 and the class numbers of discriminants -4p and -8p differ modulo 16, then 2p is noncongruent (Math. Ann. 383, 1647–1686). H2 isolates this arithmetic theorem in reduced-form notation. H3 checks the finite class-number inequalities. Credit: @Oceanswave. -/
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
end PowerfulEuclid.ClassForms

namespace PowerfulEuclid.ClassForms

def set0:List (ℕ×ℕ×ℕ):=[(241,12,20),(353,16,24),(401,20,12),(449,20,12)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set0_checked:set0.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set4:List (ℕ×ℕ×ℕ):=[(769,20,44),(977,20,28),(1009,20,28),(1201,16,40)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set4_checked:set4.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set8:List (ℕ×ℕ×ℕ):=[(1249,32,40),(1361,60,20),(1489,20,60),(1553,40,32)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set8_checked:set8.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set12:List (ℕ×ℕ×ℕ):=[(1601,56,24),(1697,28,52),(2017,12,68),(2081,60,20)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set12_checked:set12.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set16:List (ℕ×ℕ×ℕ):=[(2113,16,104),(2161,36,76),(2273,48,40),(2593,24,112)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set16_checked:set16.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set20:List (ℕ×ℕ×ℕ):=[(2609,84,28),(2689,24,64),(3041,84,44),(3089,40,32)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set20_checked:set20.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set24:List (ℕ×ℕ×ℕ):=[(3169,36,60),(3217,16,120),(3313,24,96),(3361,24,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set24_checked:set24.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set28:List (ℕ×ℕ×ℕ):=[(3617,60,68),(3761,80,24),(3793,36,140),(3889,36,52)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set28_checked:set28.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set32:List (ℕ×ℕ×ℕ):=[(4049,72,40),(4241,108,36),(4273,24,144),(4337,36,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set32_checked:set32.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set36:List (ℕ×ℕ×ℕ):=[(4513,24,160),(4657,24,112),(4673,52,60),(4801,56,88)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set36_checked:set36.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set40:List (ℕ×ℕ×ℕ):=[(5009,60,36),(5153,36,68),(5233,24,72),(5297,72,80)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set40_checked:set40.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set44:List (ℕ×ℕ×ℕ):=[(5393,72,96),(5441,68,36),(5521,60,100),(5569,32,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set44_checked:set44.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set48:List (ℕ×ℕ×ℕ):=[(5857,36,196)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set48_checked:set48.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set49:List (ℕ×ℕ×ℕ):=[(5953,44,132)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set49_checked:set49.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set50:List (ℕ×ℕ×ℕ):=[(6113,68,44)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set50_checked:set50.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set51:List (ℕ×ℕ×ℕ):=[(6257,76,84)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set51_checked:set51.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set52:List (ℕ×ℕ×ℕ):=[(6337,28,156)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set52_checked:set52.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set53:List (ℕ×ℕ×ℕ):=[(6529,80,96)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set53_checked:set53.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set54:List (ℕ×ℕ×ℕ):=[(6689,72,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set54_checked:set54.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set55:List (ℕ×ℕ×ℕ):=[(6737,76,68)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set55_checked:set55.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set56:List (ℕ×ℕ×ℕ):=[(6833,68,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set56_checked:set56.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set57:List (ℕ×ℕ×ℕ):=[(6961,52,156)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set57_checked:set57.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set58:List (ℕ×ℕ×ℕ):=[(6977,52,76)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set58_checked:set58.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set59:List (ℕ×ℕ×ℕ):=[(7121,104,40)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set59_checked:set59.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set60:List (ℕ×ℕ×ℕ):=[(7297,44,196)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set60_checked:set60.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set61:List (ℕ×ℕ×ℕ):=[(7393,32,136)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set61_checked:set61.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set62:List (ℕ×ℕ×ℕ):=[(7457,68,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set62_checked:set62.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set63:List (ℕ×ℕ×ℕ):=[(7649,116,76)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set63_checked:set63.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set64:List (ℕ×ℕ×ℕ):=[(7681,44,100)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set64_checked:set64.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set65:List (ℕ×ℕ×ℕ):=[(7793,48,88)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set65_checked:set65.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set66:List (ℕ×ℕ×ℕ):=[(7841,96,64)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set66_checked:set66.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set67:List (ℕ×ℕ×ℕ):=[(7873,44,212)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set67_checked:set67.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set68:List (ℕ×ℕ×ℕ):=[(7937,92,84)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set68_checked:set68.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set69:List (ℕ×ℕ×ℕ):=[(8161,88,112)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set69_checked:set69.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set70:List (ℕ×ℕ×ℕ):=[(8209,56,168)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set70_checked:set70.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set71:List (ℕ×ℕ×ℕ):=[(8273,64,104)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set71_checked:set71.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set72:List (ℕ×ℕ×ℕ):=[(8353,28,124)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set72_checked:set72.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set73:List (ℕ×ℕ×ℕ):=[(8369,96,48)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set73_checked:set73.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set74:List (ℕ×ℕ×ℕ):=[(8513,60,60)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set74_checked:set74.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set75:List (ℕ×ℕ×ℕ):=[(8609,160,48)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set75_checked:set75.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set76:List (ℕ×ℕ×ℕ):=[(8641,76,108)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set76_checked:set76.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set77:List (ℕ×ℕ×ℕ):=[(8689,44,100)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set77_checked:set77.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set78:List (ℕ×ℕ×ℕ):=[(8849,116,44)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set78_checked:set78.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set79:List (ℕ×ℕ×ℕ):=[(8929,60,100)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set79_checked:set79.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set80:List (ℕ×ℕ×ℕ):=[(9041,84,44)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set80_checked:set80.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set81:List (ℕ×ℕ×ℕ):=[(9137,56,88)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set81_checked:set81.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set82:List (ℕ×ℕ×ℕ):=[(9377,64,56)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set82_checked:set82.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set83:List (ℕ×ℕ×ℕ):=[(9473,80,80)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set83_checked:set83.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set84:List (ℕ×ℕ×ℕ):=[(9521,128,48)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set84_checked:set84.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set85:List (ℕ×ℕ×ℕ):=[(9601,48,144)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set85_checked:set85.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

def set86:List (ℕ×ℕ×ℕ):=[(9697,40,144)]
set_option maxRecDepth 36000 in
set_option maxHeartbeats 250000000 in
theorem set86_checked:set86.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=by decide +kernel

end PowerfulEuclid.ClassForms
namespace PowerfulEuclid.ClassForms
private theorem glue {a b:List (ℕ×ℕ×ℕ)} {p:(ℕ×ℕ×ℕ)→Bool} (ha:a.all p=true) (hb:b.all p=true):(a++b).all p=true:=by rw [List.all_append,ha,hb];rfl
def classPairs:List (ℕ×ℕ×ℕ):=set0 ++ set4 ++ set8 ++ set12 ++ set16 ++ set20 ++ set24 ++ set28 ++ set32 ++ set36 ++ set40 ++ set44 ++ set48 ++ set49 ++ set50 ++ set51 ++ set52 ++ set53 ++ set54 ++ set55 ++ set56 ++ set57 ++ set58 ++ set59 ++ set60 ++ set61 ++ set62 ++ set63 ++ set64 ++ set65 ++ set66 ++ set67 ++ set68 ++ set69 ++ set70 ++ set71 ++ set72 ++ set73 ++ set74 ++ set75 ++ set76 ++ set77 ++ set78 ++ set79 ++ set80 ++ set81 ++ set82 ++ set83 ++ set84 ++ set85 ++ set86
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem counts_checked:classPairs.all (fun v=>decide (count v.1=v.2.1 ∧ count (2*v.1)=v.2.2))=true:=
  (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue set0_checked set4_checked) set8_checked) set12_checked) set16_checked) set20_checked) set24_checked) set28_checked) set32_checked) set36_checked) set40_checked) set44_checked) set48_checked) set49_checked) set50_checked) set51_checked) set52_checked) set53_checked) set54_checked) set55_checked) set56_checked) set57_checked) set58_checked) set59_checked) set60_checked) set61_checked) set62_checked) set63_checked) set64_checked) set65_checked) set66_checked) set67_checked) set68_checked) set69_checked) set70_checked) set71_checked) set72_checked) set73_checked) set74_checked) set75_checked) set76_checked) set77_checked) set78_checked) set79_checked) set80_checked) set81_checked) set82_checked) set83_checked) set84_checked) set85_checked) set86_checked)
theorem pair_counts (v:ℕ×ℕ×ℕ) (h:v∈classPairs):count v.1=v.2.1 ∧ count (2*v.1)=v.2.2:=of_decide_eq_true (List.all_eq_true.mp counts_checked v h)
end PowerfulEuclid.ClassForms
namespace PowerfulEuclid.ClassForms

private def primeCertificate (k:ℕ):Bool:=decide (k=41 ∨ k=73 ∨ k=89 ∨ 100<k ∧ k<10000 ∧ k.Coprime (Nat.factorial 100))

private theorem cert_prime {k:ℕ} (h:primeCertificate k=true):k.Prime:=by
  rcases (of_decide_eq_true h) with rfl|rfl|rfl|⟨lo,hi,co⟩
  · norm_num1
  · norm_num1
  · norm_num1
  by_contra bad
  have sq:=Nat.minFac_sq_le_self (by omega : 0<k) bad
  have pr:=Nat.minFac_prime (show k≠1 by omega)
  have small:k.minFac≤100:=by nlinarith only [sq,hi]
  have div:=Nat.dvd_factorial pr.pos small
  have g:=Nat.dvd_gcd (Nat.minFac_dvd k) div
  rw [show k.gcd (Nat.factorial 100)=1 from co,Nat.dvd_one] at g
  exact pr.ne_one g


set_option maxRecDepth 16000 in
private theorem covered:(([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,4241,4273,4337,4513,4657,4673,5009,5297,5393,5521,5953,6113,6257,6689,6737,6833,6961,6977,7297,7393,7457,7649,7681,7793,7873,7937,8161,8273,8689,8849,8929,9041,9377,9697]:List ℕ).all (fun p=>primeCertificate p && (p%16==1) &&
  classPairs.any (fun row=>row.1==p && decide (row.2.1%16≠row.2.2%16))))=true:=by decide +kernel
theorem finite_inequalities (p:ℕ) (h:p∈([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,4241,4273,4337,4513,4657,4673,5009,5297,5393,5521,5953,6113,6257,6689,6737,6833,6961,6977,7297,7393,7457,7649,7681,7793,7873,7937,8161,8273,8689,8849,8929,9041,9377,9697]:List ℕ)):p.Prime ∧ p%16=1 ∧ count p%16≠count (2*p)%16:=by
  have cl:=List.all_eq_true.mp covered p h
  simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at cl
  obtain ⟨⟨pr,one⟩,v,mem,pv,diff⟩:=cl
  obtain ⟨p1,p2⟩:=pair_counts v mem
  exact ⟨cert_prime pr,one,by rwa [←pv,p1,p2]⟩
end PowerfulEuclid.ClassForms
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3:=PowerfulEuclid.ClassForms.finite_inequalities
